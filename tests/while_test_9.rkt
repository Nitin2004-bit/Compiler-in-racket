;; set! in both if branches
(let ([x 0])
  (begin
    (if (< x 1)
        (set! x 10)
        (set! x 20))
    x))
