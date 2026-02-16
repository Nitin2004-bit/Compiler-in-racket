;; Test 4: Move-related variables
;; x and y hold the same value, so they shouldn't interfere
(let ([x 42])
  (let ([y x])
    (let ([z (+ y 1)])
      (+ x z))))
