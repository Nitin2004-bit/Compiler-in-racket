;; Nested if in predicate context (explicate-pred If and Let cases)
(let ([x 5])
  (if (if (< x 0) #f #t)
      42
      0))
