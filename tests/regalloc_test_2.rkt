;; Test 2: Variables that interfere and need different registers
;; x and y are both live when computing z
(let ([x (+ 1 2)])
  (let ([y (+ 3 4)])
    (let ([z (+ x y)])
      z)))
