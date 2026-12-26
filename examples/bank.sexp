(module
  (struct Account (balance i64) (active i32))
  (effect db/load_account ((p0 i64)) (ref Account))
  (effect db/save_balance ((p0 i64) (p1 i64)) i32)
  (def can_withdraw ((acct (ref Account)) (amt i64)) i32
    (i32.and (i32.ne (struct.get Account.active acct) (i32.const 0)) (i32.and (i64.gt_s amt (i64.const 0)) (i64.ge_s (struct.get Account.balance acct) amt))))
  (def-eff withdraw ((acct_id i64) (amt i64)) i64
    (let (res_0 (ref Account))
      (effect-call load_account acct_id)
      (let (res_1 i32)
        (call can_withdraw res_0 amt)
        (if (result i64)
          res_1
          (let (new_bal_2 i64)
            (i64.sub (struct.get Account.balance res_0) amt)
            (let (_res_3 i32)
              (effect-call save_balance acct_id new_bal_2)
              new_bal_2))
          (i64.const -1)))))
  (export "can_withdraw" can_withdraw)
  (export "withdraw" withdraw)
)
