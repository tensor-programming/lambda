(module
  ;; Early returns (single-use continuations inline cleanly)
  (func $guard_return (export "guard_return") (param $x i32) (result i32)
    (if (i32.lt_s (local.get $x) (i32.const 0))
      (then (return (i32.const -1))))
    (if (i32.eqz (local.get $x))
      (then (return (i32.const 0))))
    (i32.mul (local.get $x) (i32.const 2)))

  ;; Multi-way br_table dispatch across nested blocks
  (func $classify (export "classify") (param $x i32) (result i32)
    (block $dflt
      (block $c2
        (block $c1
          (block $c0
            (local.get $x)
            (br_table $c0 $c1 $c2 $dflt))
          (return (i32.const 10)))
        (return (i32.const 20)))
      (return (i32.const 30)))
    (i32.const 99))

  ;; Nested blocks with conditional branch and value-carrying exit
  (func $early_exit (export "early_exit") (param $x i32) (param $y i32) (result i32)
    (block $outer (result i32)
      (block $inner
        (br_if $inner (i32.eqz (local.get $x)))
        (br $outer (i32.add (local.get $x) (local.get $y))))
      (i32.const -1)))

  ;; Value-carrying br_if inside a block used inside an outer expression
  (func $abs_plus_one (export "abs_plus_one") (param $x i32) (result i32)
    (block $b (result i32)
      (local.get $x)
      (local.get $x)
      (i32.const 0)
      (i32.ge_s)
      (br_if $b)
      (drop)
      (i32.sub (i32.const 0) (local.get $x)))
    (i32.const 1)
    (i32.add))

  ;; Live-out local mutated across branches/blocks
  (func $branch_mut_local (export "branch_mut_local") (param $x i32) (result i32)
    (local $res i32)
    (block $done
      (if (i32.eqz (local.get $x))
        (then
          (local.set $res (i32.const 42))
          (br $done)))
      (local.set $res (i32.add (local.get $x) (i32.const 100))))
    (local.get $res))

  ;; Early return combined with the WasmRes trap monad
  (func $safe_div_early_return (export "safe_div_early_return") (param $a i32) (param $b i32) (result i32)
    (if (i32.eqz (local.get $b))
      (then (return (i32.const 0))))
    (i32.div_u (local.get $a) (local.get $b)))
)
