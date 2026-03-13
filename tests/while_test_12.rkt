;; Mutable and immutable variables coexist
(let ([x 1])
  (let ([y 100])
    (begin
      (set! x (+ x 1))
      (+ x y))))
