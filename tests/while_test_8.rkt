;; While condition in begin with side effect
(let ([x 0])
  (begin
    (while (begin
             (set! x (+ x 1))
             (< x 5))
      (void))
    x))
