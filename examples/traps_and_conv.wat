(module
  ;; Trapping arithmetic (div/rem) and explicit unreachable trap
  (func $safe_div_u (export "safe_div_u") (param $a i32) (param $b i32) (result i32)
    (if (result i32) (i32.eqz (local.get $b))
      (then (i32.const 0))
      (else (i32.div_u (local.get $a) (local.get $b)))))

  (func $checked_div_s (export "checked_div_s") (param $a i32) (param $b i32) (result i32)
    (i32.div_s (local.get $a) (local.get $b)))

  (func $checked_rem_s (export "checked_rem_s") (param $a i32) (param $b i32) (result i32)
    (i32.rem_s (local.get $a) (local.get $b)))

  (func $div_plus_one (export "div_plus_one") (param $a i32) (param $b i32) (result i32)
    (i32.add (i32.div_s (local.get $a) (local.get $b)) (i32.const 1)))

  (func $require_nonneg (export "require_nonneg") (param $x i32) (result i32)
    (if (result i32) (i32.lt_s (local.get $x) (i32.const 0))
      (then (unreachable))
      (else (local.get $x))))

  ;; Non-trapping rotates and bit counts
  (func $rotl_i32 (export "rotl_i32") (param $x i32) (param $k i32) (result i32)
    (i32.rotl (local.get $x) (local.get $k)))

  (func $rotr_i32 (export "rotr_i32") (param $x i32) (param $k i32) (result i32)
    (i32.rotr (local.get $x) (local.get $k)))

  (func $clz_i32 (export "clz_i32") (param $x i32) (result i32)
    (i32.clz (local.get $x)))

  (func $ctz_i32 (export "ctz_i32") (param $x i32) (result i32)
    (i32.ctz (local.get $x)))

  (func $popcnt_i32 (export "popcnt_i32") (param $x i32) (result i32)
    (i32.popcnt (local.get $x)))

  ;; Non-trapping integer conversions and sign extensions
  (func $roundtrip_s (export "roundtrip_s") (param $x i32) (result i32)
    (i32.wrap_i64 (i64.extend_i32_s (local.get $x))))

  (func $roundtrip_u (export "roundtrip_u") (param $x i32) (result i32)
    (i32.wrap_i64 (i64.extend_i32_u (local.get $x))))

  (func $sign_ext8 (export "sign_ext8") (param $x i32) (result i32)
    (i32.extend8_s (local.get $x)))
)
