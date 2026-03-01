;; Test 4: Nested 'and' and 'or'
;; (or (and #t #f) (and #t #t)) => (or #f #t) => #t
(if (or (and #t #f) (and #t #t)) 42 0)
