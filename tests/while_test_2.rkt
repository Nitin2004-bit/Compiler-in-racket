;; while loop with mutation and accumulation
(let ([i 0])
  (let ([s 0])
    (begin
      (while (< i 5)
        (begin
          (set! s (+ s i))
          (set! i (+ i 1))))
      s)))
