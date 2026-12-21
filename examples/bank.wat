(module
  ;; WasmGC typed business record (no linear memory, immutable fields)
  (type $Account (struct (field $balance i64) (field $active i32)))

  ;; External side effects declared explicitly as host imports
  (import "db" "load_account" (func $load_account (param i64) (result (ref $Account))))
  (import "db" "save_balance" (func $save_balance (param i64 i64) (result i32)))

  ;; Pure business-logic rule:
  ;; Returns 1 iff account is active, amt > 0, and balance >= amt.
  (func $can_withdraw (export "can_withdraw") (param $acct (ref $Account)) (param $amt i64) (result i32)
    (i32.and
      (i32.ne (struct.get $Account $active (local.get $acct)) (i32.const 0))
      (i32.and
        (i64.gt_s (local.get $amt) (i64.const 0))
        (i64.ge_s (struct.get $Account $balance (local.get $acct)) (local.get $amt)))))

  ;; Effectful workflow:
  ;; Loads the account, validates the withdrawal, persists the new balance if allowed,
  ;; and returns the new balance (or -1 on rejection).
  (func $withdraw (export "withdraw") (param $acct_id i64) (param $amt i64) (result i64)
    (local $acct (ref $Account))
    (local $new_bal i64)
    (local.set $acct (call $load_account (local.get $acct_id)))
    (if (result i64) (call $can_withdraw (local.get $acct) (local.get $amt))
      (then
        (local.set $new_bal
          (i64.sub (struct.get $Account $balance (local.get $acct)) (local.get $amt)))
        (drop (call $save_balance (local.get $acct_id) (local.get $new_bal)))
        (local.get $new_bal))
      (else
        (i64.const -1))))
)
