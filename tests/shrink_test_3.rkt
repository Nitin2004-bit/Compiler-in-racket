;; Test 3: 'and' short-circuits - first false
;; (and #f #t) => #f
(if (and #f #t) 0 42)
