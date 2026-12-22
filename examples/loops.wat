(module
  ;; Simple counter loop: sums 0 + 1 + ... + n
  (func $sum_to_n (export "sum_to_n") (param $n i32) (result i32)
    (local $i i32)
    (local $acc i32)
    (loop $L
      (if (i32.le_s (local.get $i) (local.get $n))
        (then
          (local.set $acc (i32.add (local.get $acc) (local.get $i)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $L))))
    (local.get $acc))

  ;; Value-returning loop with early break to an enclosing block
  (func $first_ge_ten (export "first_ge_ten") (param $x i32) (result i32)
    (block $done (result i32)
      (loop $L (result i32)
        (if (i32.ge_s (local.get $x) (i32.const 10))
          (then (br $done (local.get $x))))
        (local.set $x (i32.add (local.get $x) (i32.const 3)))
        (br $L))))

  ;; Nested loops where inner loop increments outer loop via br $outer
  (func $nested_mul (export "nested_mul") (param $rows i32) (param $cols i32) (result i32)
    (local $r i32)
    (local $c i32)
    (local $total i32)
    (loop $outer
      (if (i32.lt_s (local.get $r) (local.get $rows))
        (then
          (local.set $c (i32.const 0))
          (loop $inner
            (if (i32.lt_s (local.get $c) (local.get $cols))
              (then
                (local.set $total (i32.add (local.get $total) (i32.const 1)))
                (local.set $c (i32.add (local.get $c) (i32.const 1)))
                (br $inner))))
          (local.set $r (i32.add (local.get $r) (i32.const 1)))
          (br $outer))))
    (local.get $total))

  ;; Direct recursion: factorial (wrapping i32)
  (func $fact (export "fact") (param $n i32) (result i32)
    (if (result i32) (i32.le_s (local.get $n) (i32.const 1))
      (then (i32.const 1))
      (else
        (i32.mul
          (local.get $n)
          (call $fact (i32.sub (local.get $n) (i32.const 1)))))))

  ;; Mutual recursion: is_even / is_odd
  (func $is_even (export "is_even") (param $n i32) (result i32)
    (if (result i32) (i32.eqz (local.get $n))
      (then (i32.const 1))
      (else (call $is_odd (i32.sub (local.get $n) (i32.const 1))))))

  (func $is_odd (export "is_odd") (param $n i32) (result i32)
    (if (result i32) (i32.eqz (local.get $n))
      (then (i32.const 0))
      (else (call $is_even (i32.sub (local.get $n) (i32.const 1))))))

  ;; Non-recursive wrapper calling a fueled recursive function
  (func $fact_plus_one (export "fact_plus_one") (param $n i32) (result i32)
    (i32.add (call $fact (local.get $n)) (i32.const 1)))
)
