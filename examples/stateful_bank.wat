(module
  ;; WasmGC typed business record
  (type $Account (struct (field $balance i64) (field $active i32)))

  ;; Host effects (encoded via StateM / StateResM under `--effects stateful`)
  (import "db" "load_account" (func $load_account (param i64) (result (ref $Account))))
  (import "db" "save_balance" (func $save_balance (param i64 i64) (result i32)))

  ;; Pure business-logic rule (stays pure even under `--effects stateful`)
  (func $can_withdraw (export "can_withdraw") (param $acct (ref $Account)) (param $amt i64) (result i32)
    (i32.and
      (i32.ne (struct.get $Account $active (local.get $acct)) (i32.const 0))
      (i32.and
        (i64.gt_s (local.get $amt) (i64.const 0))
        (i64.ge_s (struct.get $Account $balance (local.get $acct)) (local.get $amt)))))

  ;; Single stateful withdrawal: returns new balance or -1 if rejected.
  (func $withdraw_once (export "withdraw_once") (param $acct_id i64) (param $amt i64) (result i64)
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

  ;; Two sequential withdrawals where the second `load_account` must observe
  ;; the updated balance written by the first `save_balance`.
  (func $double_withdraw (export "double_withdraw")
    (param $acct_id i64) (param $amt1 i64) (param $amt2 i64) (result i64)
    (local $first i64)
    (local.set $first (call $withdraw_once (local.get $acct_id) (local.get $amt1)))
    (if (result i64) (i64.lt_s (local.get $first) (i64.const 0))
      (then (i64.const -1))
      (else (call $withdraw_once (local.get $acct_id) (local.get $amt2)))))

  ;; Combined stateful + trapping workflow (`StateResM`):
  ;; Divides `total` by `parts` (traps DivByZero if parts == 0) before withdrawing.
  (func $withdraw_split (export "withdraw_split")
    (param $acct_id i64) (param $total i64) (param $parts i64) (result i64)
    (call $withdraw_once
      (local.get $acct_id)
      (i64.div_s (local.get $total) (local.get $parts))))
)
