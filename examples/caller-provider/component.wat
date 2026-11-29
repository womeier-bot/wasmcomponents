;; A no-merge, memory-free composition baseline.
;; The provider and caller are distinct component instances. Their boundary
;; is lifted and lowered explicitly; no core module is rewritten.
(component
  (component $provider
    (core module $arithmetic
      (func (export "subtract") (param i32 i32) (result i32)
        local.get 0
        local.get 1
        i32.sub))
    (core instance $arithmetic-instance (instantiate $arithmetic))
    (func (export "subtract") (param "a" u32) (param "b" u32) (result u32)
      (canon lift (core func $arithmetic-instance "subtract"))))

  (component $caller
    (import "subtract"
      (func $subtract (param "a" u32) (param "b" u32) (result u32)))
    (core func $subtract-core (canon lower (func $subtract)))
    (core module $forward
      (import "provider" "subtract"
        (func $subtract (param i32 i32) (result i32)))
      (func (export "run") (param i32 i32) (result i32)
        local.get 0
        local.get 1
        call $subtract))
    (core instance $forward-instance
      (instantiate $forward
        (with "provider" (instance
          (export "subtract" (func $subtract-core))))))
    (func (export "run") (param "a" u32) (param "b" u32) (result u32)
      (canon lift (core func $forward-instance "run"))))

  (instance $provider-instance (instantiate $provider))
  (alias export $provider-instance "subtract" (func $subtract))
  (instance $caller-instance
    (instantiate $caller (with "subtract" (func $subtract))))
  (alias export $caller-instance "run" (func $run))
  (export "run" (func $run)))
