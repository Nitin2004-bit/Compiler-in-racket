;; Count down to zero
(let ([x 3])
  (begin
    (while (> x 0)
      (set! x (- x 1)))
    x))
