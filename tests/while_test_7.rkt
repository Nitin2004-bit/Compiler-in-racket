;; Nested while loops with outer-variable mutation
(let ([i 0])
  (let ([acc 0])
    (begin
      (while (< i 3)
        (begin
          (let ([j 0])
            (while (< j 2)
              (begin
                (set! acc (+ acc i))
                (set! j (+ j 1)))))
          (set! i (+ i 1))))
      acc)))
