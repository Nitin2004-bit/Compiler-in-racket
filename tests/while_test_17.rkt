;; If-then-else where one branch is a loop and the other is straight-line
(let ([x 1])
  (let ([y 2])
    (begin
      (if (< x y)
          (while (< x 7)
            (set! x (+ x 2)))
          (set! y (+ y 100)))
      (+ x y))))
