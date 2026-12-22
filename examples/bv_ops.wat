(module
  ;; Pure fixed-width bitvector examples exercising wrapping overflow,
  ;; unsigned comparison, and signed vs. unsigned right shifts.
  (func $wrap_add_i32 (export "wrap_add_i32") (param $x i32) (param $y i32) (result i32)
    (i32.add (local.get $x) (local.get $y)))

  (func $is_lt_unsigned (export "is_lt_unsigned") (param $x i32) (param $y i32) (result i32)
    (i32.lt_u (local.get $x) (local.get $y)))

  (func $arith_shr (export "arith_shr") (param $x i32) (param $s i32) (result i32)
    (i32.shr_s (local.get $x) (local.get $s)))

  (func $logic_shr (export "logic_shr") (param $x i32) (param $s i32) (result i32)
    (i32.shr_u (local.get $x) (local.get $s)))
)
