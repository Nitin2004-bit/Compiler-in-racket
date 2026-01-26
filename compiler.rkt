#lang racket
(require racket/set racket/stream)
(require racket/fixnum)
(require "interp-Lint.rkt")
(require "interp-Lvar.rkt")
(require "interp-Cvar.rkt")
(require "interp.rkt")
(require "type-check-Lvar.rkt")
(require "type-check-Cvar.rkt")
(require "utilities.rkt")
(provide (all-defined-out))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Lint examples
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The following compiler pass is just a silly one that doesn't change
;; anything important, but is nevertheless an example of a pass. It
;; flips the arguments of +. -Jeremy
(define (flip-exp e)
  (match e
    [(Var x) e]
    [(Prim 'read '()) (Prim 'read '())]
    [(Prim '- (list e1)) (Prim '- (list (flip-exp e1)))]
    [(Prim '+ (list e1 e2)) (Prim '+ (list (flip-exp e2) (flip-exp e1)))]))

(define (flip-Lint e)
  (match e
    [(Program info e) (Program info (flip-exp e))]))


;; Next we have the partial evaluation pass described in the book.
(define (pe-neg r)
  (match r
    [(Int n) (Int (fx- 0 n))]
    [else (Prim '- (list r))]))

(define (pe-add r1 r2)
  (match* (r1 r2)
    [((Int n1) (Int n2)) (Int (fx+ n1 n2))]
    [(_ _) (Prim '+ (list r1 r2))]))

(define (pe-exp e)
  (match e
    [(Int n) (Int n)]
    [(Prim 'read '()) (Prim 'read '())]
    [(Prim '- (list e1)) (pe-neg (pe-exp e1))]
    [(Prim '+ (list e1 e2)) (pe-add (pe-exp e1) (pe-exp e2))]
    [(Prim '- (list e1 e2)) (pe-add (pe-exp e1) (pe-neg (pe-exp e2)))]
    ))

(define (pe-Lint p)
  (match p
    [(Program info e) (Program info (pe-exp e))]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; HW1 Passes
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (uniquify-exp env)
  (lambda (e)
    (match e
      [(Var x)
       (Var (dict-ref env x (lambda () (error 'uniquify-exp "unbound variable ~a" x))))]
      [(Int n) (Int n)]
      [(Let x e body)
       (let* ([x^ (gensym x)]
              [rhs ((uniquify-exp env) e)]
              [env^ (cons (cons x x^) env)]
              [body^ ((uniquify-exp env^) body)])
         (Let x^ rhs body^))]
      [(Prim op es)
       (Prim op (for/list ([e es]) ((uniquify-exp env) e)))])))

;; uniquify : Lvar -> Lvar
(define (uniquify p)
  (match p
    [(Program info e) (Program info ((uniquify-exp '()) e))]))

;; remove-complex-opera* : Lvar -> Lvar^mon
(define (remove-complex-opera* p)
  ;; Ensure primitive operands are atomic by introducing let-bound temps.
  (define (insert-lets bindings body)
    (foldr (lambda (b acc)
             (match b
               [(cons x rhs) (Let x rhs acc)]))
           body
           bindings))

  (define (rco-exp e)
    (match e
      [(Int n) (Int n)]
      [(Var x) (Var x)]
      [(Let x rhs body)
       (Let x (rco-exp rhs) (rco-exp body))]
      [(Prim op es)
       (define-values (as bindings)
         (for/fold ([args '()] [bs '()]) ([e es])
           (define-values (a b) (rco-atom e))
           (values (append args (list a)) (append bs b))))
       (insert-lets bindings (Prim op as))]))

  (define (rco-atom e)
    (match e
      [(Int n) (values (Int n) '())]
      [(Var x) (values (Var x) '())]
      [else
       (define tmp (gensym 'tmp))
       (define e^ (rco-exp e))
       (values (Var tmp) (list (cons tmp e^)))]))

  (match p
    [(Program info e) (Program info (rco-exp e))]))

;; explicate-control : Lvar^mon -> Cvar
(define (explicate-control p)
  ;; Convert Lvar expressions to Cvar with explicit control flow.
  ;; The input has been through remove-complex-opera*, so it's in A-normal form.
  ;; We convert Let bindings into assignments within a sequence.
  
  (define (ec-exp e)
    (match e
      [(Int n) (Return (Int n))]
      [(Var x) (Return (Var x))]
      [(Prim op es) (Return (Prim op es))]
      [(Let x rhs body)
       ;; Convert the rhs to a tail (might be a Seq)
       (define rhs-tail (ec-exp rhs))
       ;; Get the final value from rhs-tail to assign to x
       (define rhs-val (get-return-val rhs-tail))
       ;; Create assignment for x
       (define assign (Assign (Var x) rhs-val))
       ;; Get tail for body
       (define body-tail (ec-exp body))
       ;; Combine rhs-tail, assignment, and body-tail into one sequence
       ;; The rhs-tail might be (Seq s1 (Seq s2 (Return v)))
       ;; We need to flatten this into a single sequence
       (combine-tails rhs-tail assign body-tail)]))
  
  ;; Extract the return value from a tail
  (define (get-return-val tail)
    (match tail
      [(Return e) e]
      [(Seq _ t) (get-return-val t)]
      [else (error 'ec-exp "unexpected tail ~a" tail)]))
  
  ;; Combine rhs-tail (which is the result of ec-exp on rhs),
  ;; an assignment, and body-tail into one sequence
  (define (combine-tails rhs-tail assign body-tail)
    (match rhs-tail
      [(Return _) 
       ;; Simple case: rhs-tail is just (Return v)
       (Seq assign body-tail)]
      [(Seq s t)
       ;; rhs-tail is (Seq s t), so we prepend that and then add assign
       (Seq s (combine-tails t assign body-tail))]))

  
  (match p
    [(Program info e)
     (define tail (ec-exp e))
     (CProgram info `((start . ,tail)))]))





;; select-instructions : Cvar -> x86var
(define (select-instructions p)
  (error "TODO: code goes here (select-instructions)"))

;; assign-homes : x86var -> x86var
(define (assign-homes p)
  (error "TODO: code goes here (assign-homes)"))

;; patch-instructions : x86var -> x86int
(define (patch-instructions p)
  (error "TODO: code goes here (patch-instructions)"))

;; prelude-and-conclusion : x86int -> x86int
(define (prelude-and-conclusion p)
  (error "TODO: code goes here (prelude-and-conclusion)"))

;; Define the compiler passes to be used by interp-tests and the grader
;; Note that your compiler file (the file that defines the passes)
;; must be named "compiler.rkt"
(define compiler-passes
  `(
    ;; Uncomment the following passes as you finish them.
    ("uniquify" ,uniquify ,interp_Lvar ,type-check-Lvar)
    ("remove complex opera*" ,remove-complex-opera* ,interp_Lvar ,type-check-Lvar)
    ("explicate control" ,explicate-control ,interp-Cvar ,type-check-Cvar)
     ;; ("instruction selection" ,select-instructions ,interp-pseudo-x86-0)
     ;; ("assign homes" ,assign-homes ,interp-x86-0)
     ;; ("patch instructions" ,patch-instructions ,interp-x86-0)
     ;; ("prelude-and-conclusion" ,prelude-and-conclusion ,interp-x86-0)
     ))
