;; begin in predicate context
(let ([x 0])
  (if (begin
        (set! x 41)
        (< x 42))
      (+ x 1)
      0))
