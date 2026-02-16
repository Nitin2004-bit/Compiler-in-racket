;; Test 1: Simple case - few variables that all fit in registers
;; Two variables that don't interfere (sequential use)
(let ([x (+ 10 20)])
  (let ([y (+ x 5)])
    y))
