;; One branch mutates x, the other is effect-only; checks join liveness
(let ([i 1])
  (let ([x 0])
    (let ([flip #t])
      (begin
        (while (<= i 6)
          (begin
            (if flip
                (set! x (+ x i))
                (void))
            (set! flip (not flip))
            (set! i (+ i 1))))
        x))))
