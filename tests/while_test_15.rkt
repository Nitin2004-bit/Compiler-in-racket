;; Nested if inside while; accumulator stays live across back-edge
(let ([i 0])
  (let ([acc 1])
    (begin
      (while (< i 6)
        (begin
          (if (eq? i 3)
              (set! acc (+ acc 10))
              (set! acc (+ acc i)))
          (set! i (+ i 1))))
      acc)))
