;; begin with pure expressions and one effectful expression
(let ([x 1])
  (begin
    (+ 1 2)
    (if #t 4 5)
    (set! x (+ x 41))
    x))
