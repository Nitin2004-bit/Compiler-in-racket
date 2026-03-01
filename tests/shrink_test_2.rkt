;; Test 2: Basic 'or' - first false, second true
;; (or #f #t) => #t
(if (or #f #t) 42 0)
