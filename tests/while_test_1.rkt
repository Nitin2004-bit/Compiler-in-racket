;; set! and begin/get behavior
(let ([x 0])
  (begin
    (set! x 42)
    x))
