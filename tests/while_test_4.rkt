;; shrink interaction with set! via and
(let ([x 1])
  (begin
    (if (and #t #t)
        (set! x 42)
        (set! x 0))
    x))
