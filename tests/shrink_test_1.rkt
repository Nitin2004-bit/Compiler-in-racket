;; Test 1: Basic 'and' - both true
;; (and #t #t) => #t => 1 when converted to int for output
(if (and #t #t) 42 0)
