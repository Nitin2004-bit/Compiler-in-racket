;; set! result has type Void, assignment context exercises explicate-assign
(let ([x 0])
  (let ([u (set! x 42)])
    x))
