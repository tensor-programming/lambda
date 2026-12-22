(module
  ;; Immutable WasmGC array type
  (type $I32Arr (array i32))

  ;; Recursive WasmGC type group (linked list of i32)
  (rec
    (type $Node (struct
      (field $head i32)
      (field $tail (ref null $Node)))))

  ;; 1-level empty-base WasmGC subtype hierarchy (lifted to a tagged union / Variant)
  (type $Shape (sub (struct)))
  (type $Circle (sub $Shape (struct (field $radius i32))))
  (type $Rect (sub $Shape (struct (field $w i32) (field $h i32))))

  ;; Allocate an immutable array filled with `init` of length `len` and return its length.
  (func $make_arr_len (export "make_arr_len") (param $init i32) (param $len i32) (result i32)
    (array.len (array.new $I32Arr (local.get $init) (local.get $len))))

  ;; Build a 3-element fixed array and read at `idx` (traps OutOfBounds when idx >= 3).
  (func $fixed_arr_get (export "fixed_arr_get")
    (param $a i32) (param $b i32) (param $c i32) (param $idx i32) (result i32)
    (array.get $I32Arr
      (array.new_fixed $I32Arr 3 (local.get $a) (local.get $b) (local.get $c))
      (local.get $idx)))

  ;; Loop over an immutable array and sum all elements.
  (func $sum_array (export "sum_array") (param $init i32) (param $len i32) (result i32)
    (local $arr (ref $I32Arr))
    (local $i i32)
    (local $acc i32)
    (local.set $arr (array.new $I32Arr (local.get $init) (local.get $len)))
    (block $done
      (loop $loop
        (br_if $done (i32.ge_u (local.get $i) (array.len (local.get $arr))))
        (local.set $acc
          (i32.add (local.get $acc) (array.get $I32Arr (local.get $arr) (local.get $i))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $loop)))
    (local.get $acc))

  ;; Construct a two-element recursive linked list: [a, b].
  (func $make_two_list (export "make_two_list") (param $a i32) (param $b i32) (result (ref $Node))
    (struct.new $Node
      (local.get $a)
      (struct.new $Node
        (local.get $b)
        (ref.null $Node))))

  ;; Recursively sum a nullable linked list using `br_on_null`.
  (func $list_sum (export "list_sum") (param $node (ref null $Node)) (result i32)
    (local $nn (ref $Node))
    (block $is_null
      (local.set $nn (br_on_null $is_null (local.get $node)))
      (return
        (i32.add
          (struct.get $Node $head (local.get $nn))
          (call $list_sum (struct.get $Node $tail (local.get $nn))))))
    (i32.const 0))

  ;; Convenience wrapper: construct [a, b] and sum it.
  (func $make_two_list_sum (export "make_two_list_sum") (param $a i32) (param $b i32) (result i32)
    (call $list_sum (call $make_two_list (local.get $a) (local.get $b))))

  ;; Subtype test (`ref.test`).
  (func $is_circle (export "is_circle") (param $s (ref $Shape)) (result i32)
    (ref.test (ref $Circle) (local.get $s)))

  ;; Subtype cast (`ref.cast`, traps CastFailure if `$s` is not a `$Circle`).
  (func $circle_radius (export "circle_radius") (param $s (ref $Shape)) (result i32)
    (struct.get $Circle $radius (ref.cast (ref $Circle) (local.get $s))))

  ;; Pattern match over subtype hierarchy using `br_on_cast`.
  (func $shape_score (export "shape_score") (param $s (ref $Shape)) (result i32)
    (local $c (ref $Circle))
    (local $r (ref $Rect))
    (block $is_circle (result (ref $Circle))
      (drop (br_on_cast $is_circle (ref $Shape) (ref $Circle) (local.get $s)))
      (block $is_rect (result (ref $Rect))
        (drop (br_on_cast $is_rect (ref $Shape) (ref $Rect) (local.get $s)))
        (return (i32.const 0)))
      (local.set $r)
      (return
        (i32.mul
          (struct.get $Rect $w (local.get $r))
          (struct.get $Rect $h (local.get $r)))))
    (local.set $c)
    (struct.get $Circle $radius (local.get $c)))

  ;; Scalar wrappers over `$Shape` so differential harnesses can call them directly.
  (func $test_circle_score (export "test_circle_score") (param $r i32) (result i32)
    (call $shape_score (struct.new $Circle (local.get $r))))

  (func $test_rect_score (export "test_rect_score") (param $w i32) (param $h i32) (result i32)
    (call $shape_score (struct.new $Rect (local.get $w) (local.get $h))))

  (func $test_cast_rect_as_circle (export "test_cast_rect_as_circle") (param $w i32) (param $h i32) (result i32)
    (call $circle_radius (struct.new $Rect (local.get $w) (local.get $h))))

  (func $test_is_circle_on_circle (export "test_is_circle_on_circle") (param $r i32) (result i32)
    (call $is_circle (struct.new $Circle (local.get $r))))

  (func $test_is_circle_on_rect (export "test_is_circle_on_rect") (param $w i32) (param $h i32) (result i32)
    (call $is_circle (struct.new $Rect (local.get $w) (local.get $h))))

  ;; Keyword escaping (`match`, `end`) and collision disambiguation (`foo-bar` vs `foo_bar`).
  (func $keyword_collision (export "keyword_collision")
    (param $match i32) (param $end i32) (param $foo-bar i32) (param $foo_bar i32) (result i32)
    (i32.add
      (i32.add (local.get $match) (local.get $end))
      (i32.add (local.get $foo-bar) (local.get $foo_bar))))
)
