;; Test 5: Complex interference patterns
;; Mix of interfering and non-interfering variables
;; Some variables die early, allowing their registers to be reused
(let ([a (+ 1 2)])
  (let ([b (+ a 3)])
    (let ([c (+ 4 5)])
      (let ([d (+ b c)])
        ;; a is dead here, its register can be reused
        (let ([e (+ d 6)])
          (let ([f (+ e 7)])
            ;; c is dead here
            (let ([g (+ d f)])
              (let ([h (+ g 8)])
                (+ e h)))))))))
