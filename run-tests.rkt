#! /usr/bin/env racket
#lang racket

(require "utilities.rkt")
(require "interp-Lvar.rkt")
(require "interp-Lif.rkt")
(require "interp-Lwhile.rkt")
(require "interp-Cvar.rkt")
(require "interp-Cif.rkt")
(require "interp-Cwhile.rkt")
(require "interp.rkt")
(require "type-check-Lif.rkt")
(require "type-check-Lwhile.rkt")
(require "type-check-Cif.rkt")
(require "type-check-Cwhile.rkt")
(require "compiler.rkt")
;(debug-level 1)
;(AST-output-syntax 'concrete-syntax)

;; all the files in the tests/ directory with extension ".rkt".
(define all-tests
  (map (lambda (p) (car (string-split (path->string p) ".")))
       (filter (lambda (p)
                 (string=? (cadr (string-split (path->string p) ".")) "rkt"))
               (directory-list (build-path (current-directory) "tests")))))

(define (tests-for r)
  (map (lambda (p)
         (caddr (string-split p "_")))
       (filter
        (lambda (p)
          (string=? r (car (string-split p "_"))))
        all-tests)))

;; The following tests the intermediate-language outputs of the passes.
; (debug-level 1)

;; Test Lif passes (shrink then uniquify)
(define lif-passes
  `(("shrink" ,shrink ,interp-Lif ,type-check-Lif)
    ("uniquify" ,uniquify ,interp-Lif ,type-check-Lif)))
(interp-tests "shrink" #f lif-passes interp-Lif "shrink_test" (tests-for "shrink"))

(define cif-passes
  `(("shrink" ,shrink ,interp-Lif ,type-check-Lif)
    ("uniquify" ,uniquify ,interp-Lif ,type-check-Lif)
    ("explicate_control" ,explicate-control ,interp-Cif ,type-check-Cif)
    ("select_instructions" ,select-instructions ,interp-pseudo-x86-1)
    ("uncover_live" ,uncover_live ,interp-pseudo-x86-1)
    ("build_interference" ,build_interference ,interp-pseudo-x86-1)
    ("allocate_registers" ,allocate_registers ,interp-pseudo-x86-1)
    ("patch_instructions" ,patch-instructions ,interp-x86-1)))
(interp-tests "explicate" #f cif-passes interp-Lif "explicate_test" (tests-for "explicate"))

(define while-passes
  `(("shrink" ,shrink ,interp-Lwhile ,type-check-Lwhile)
    ("uniquify" ,uniquify ,interp-Lwhile ,type-check-Lwhile)
    ("uncover_get!" ,uncover-get! ,interp-Lwhile ,type-check-Lwhile)
    ("remove_complex_opera*" ,remove-complex-opera* ,interp-Lwhile ,type-check-Lwhile)
    ("explicate_control" ,explicate-control ,interp-Cwhile ,type-check-Cwhile)
    ("select_instructions" ,select-instructions ,interp-pseudo-x86-1)))
(interp-tests "while" #f while-passes interp-Lwhile "while_test" (tests-for "while"))

(interp-tests "var" #f compiler-passes interp_Lvar "var_test" (tests-for "var"))
(interp-tests "varhard" #f compiler-passes interp_Lvar "varhard_test" (tests-for "varhard"))
(interp-tests "regalloc" #f compiler-passes interp_Lvar "regalloc_test" (tests-for "regalloc"))

;; Uncomment the following when all the passes are complete to
;; test the final x86 code.
;; Note: var tests need .res files with expected output for compiler-tests to work
;;(compiler-tests "var" #f compiler-passes "var_test" (tests-for "var"))
(compiler-tests "varhard" #f compiler-passes "varhard_test" (tests-for "varhard"))
(compiler-tests "regalloc" #f compiler-passes "regalloc_test" (tests-for "regalloc"))
