;; Sum 1..5 in a loop
(let ([x 5])
  (let ([y 0])
    (begin
      (while (> x 0)
        (begin
          (set! y (+ y x))
          (set! x (- x 1))))
      y)))
