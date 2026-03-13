;; while condition false initially
(let ([x 7])
  (begin
    (while #f
      (set! x 0))
    x))
