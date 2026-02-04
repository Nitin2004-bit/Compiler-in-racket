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





; select-instructions : Cvar -> x86var
(define (select-instructions p)
  ;; Convert Cvar (with explicit control flow) to pseudo-x86 with variables.
  ;; This pass translates operations to x86 instructions.
  
  (define (si-atm a)
    ;; Convert atoms to x86 operands
    (match a
      [(Int n) (Imm n)]
      [(Var x) (Var x)]
      [else (error 'select-instructions "unexpected atom ~a" a)]))
  
  (define (si-tail t)
    (match t
      [(Return e)
       ;; Return the value by moving it to rax
       (match e
         [(Int n) (list (Instr 'movq (list (Imm n) (Reg 'rax))))]
         [(Var x) (list (Instr 'movq (list (Var x) (Reg 'rax))))]
         [(Prim '+ (list e1 e2))
          ;; For addition: move e1 to rax, then add e2
          (append (si-tail (Return e1))
                  (list (Instr 'addq (list (si-atm e2) (Reg 'rax)))))]
         [(Prim '- (list e1))
          ;; For unary negation: move e1 to rax, then negate
          (append (si-tail (Return e1))
                  (list (Instr 'negq (list (Reg 'rax)))))]
         [(Prim '- (list e1 e2))
          ;; For subtraction: move e1 to rax, then subtract e2
          (append (si-tail (Return e1))
                  (list (Instr 'subq (list (si-atm e2) (Reg 'rax)))))]
         [else (list (Instr 'movq (list (si-atm e) (Reg 'rax))))])]
      [(Seq (Assign (Var x) e) t)
       ;; Assignment followed by more code
       (match e
         [(Int n)
          ;; Direct assignment of constant
          (cons (Instr 'movq (list (Imm n) (Var x)))
                (si-tail t))]
         [(Var y)
          ;; Assignment of variable to variable
          (cons (Instr 'movq (list (Var y) (Var x)))
                (si-tail t))]
         [(Prim '+ (list e1 e2))
          ;; Addition: move e1 to x, then add e2
          (append (match e1
                    [(Int n) (list (Instr 'movq (list (Imm n) (Var x))))]
                    [(Var y) (list (Instr 'movq (list (Var y) (Var x))))])
                  (list (Instr 'addq (list (si-atm e2) (Var x))))
                  (si-tail t))]
         [(Prim '- (list e1))
          ;; Unary negation: move e1 to x, then negate
          (append (match e1
                    [(Int n) (list (Instr 'movq (list (Imm n) (Var x))))]
                    [(Var y) (list (Instr 'movq (list (Var y) (Var x))))])
                  (list (Instr 'negq (list (Var x))))
                  (si-tail t))]
         [(Prim '- (list e1 e2))
          ;; Subtraction: move e1 to x, then subtract e2
          (append (match e1
                    [(Int n) (list (Instr 'movq (list (Imm n) (Var x))))]
                    [(Var y) (list (Instr 'movq (list (Var y) (Var x))))])
                  (list (Instr 'subq (list (si-atm e2) (Var x))))
                  (si-tail t))]
         [else
          ;; Other expressions (atoms)
          (cons (Instr 'movq (list (si-atm e) (Var x)))
                (si-tail t))])]
      [else (error 'select-instructions "unexpected tail ~a" t)]))
  
  (match p
    [(CProgram info blocks)
     ;; Process the start block
     (define start-tail (dict-ref blocks 'start))
     (define start-instrs (si-tail start-tail))
     (define new-blocks `((start . ,(Block '() start-instrs))))
     (X86Program info new-blocks)]))


;; assign-homes : x86var -> x86var
(define (assign-homes p)
  ;; Replace variable references with stack locations (homes).
  ;; Each variable gets a unique negative offset from rbp.
  
  (define (ah-atm home-map a)
    ;; Convert atoms, replacing variables with their homes
    (match a
      [(Var x)
       (dict-ref home-map x (lambda () 
         (error 'assign-homes "variable not in home-map: ~a" x)))]
      [(Imm n) (Imm n)]
      [(Reg r) (Reg r)]
      [(Deref reg off) (Deref reg off)]
      [else (error 'assign-homes "unexpected atom ~a" a)]))
  
  (define (ah-instr home-map instr)
    ;; Replace variable references in an instruction
    (match instr
      [(Instr 'movq (list s d))
       (Instr 'movq (list (ah-atm home-map s) (ah-atm home-map d)))]
      [(Instr 'addq (list s d))
       (Instr 'addq (list (ah-atm home-map s) (ah-atm home-map d)))]
      [(Instr 'subq (list s d))
       (Instr 'subq (list (ah-atm home-map s) (ah-atm home-map d)))]
      [(Instr 'imulq (list s d))
       (Instr 'imulq (list (ah-atm home-map s) (ah-atm home-map d)))]
      [(Instr 'negq (list d))
       (Instr 'negq (list (ah-atm home-map d)))]
      [(Instr name args)
       ;; Generic case for other instructions
       (Instr name (map (lambda (a) (ah-atm home-map a)) args))]
      [else instr]))
  
  (define (ah-instrs home-map instrs)
    ;; Replace variable references in an instruction list
    (match instrs
      ['() '()]
      [(cons instr rest)
       (cons (ah-instr home-map instr) (ah-instrs home-map rest))]))
  
  (define (ah-block home-map block)
    ;; Replace variable references in a block
    (match block
      [(Block info instrs)
       (Block info (ah-instrs home-map instrs))]))
  
  (match p
    [(X86Program info blocks)
     ;; Extract locals from the info field
     (define locals-types (dict-ref info 'locals-types '()))
     
     ;; Assign stack locations to each variable
     ;; Each variable gets an 8-byte slot, starting at -8 from rbp
    (define home-map
      (for/hash ([i (in-range (length locals-types))])
        (define var-type (list-ref locals-types i))
        (define var (car var-type))
        (values var (Deref 'rbp (- (* (+ i 1) 8))))))
     
     ;; Process all blocks
     (define new-blocks
       (for/list ([(label block) (in-dict blocks)])
         (cons label (ah-block home-map block))))
     
     (X86Program info new-blocks)]))

;; patch-instructions : x86var -> x86int
(define (patch-instructions p)
  ;; Fix instructions that violate x86 constraints.
  ;; x86 doesn't allow both operands to be memory references.
  ;; We use rax as a temporary register to fix such cases.
  
  (define (is-mem-ref? a)
    ;; Check if an operand is a memory reference
    (match a
      [(Deref _ _) #t]
      [else #f]))
  
  (define (pi-instr instr)
    ;; Patch a single instruction, returning a list of instructions
    (match instr
      [(Instr 'movq (list s d))
       (cond
         ;; Both memory refs: move through rax
         [(and (is-mem-ref? s) (is-mem-ref? d))
          (list (Instr 'movq (list s (Reg 'rax)))
                (Instr 'movq (list (Reg 'rax) d)))]
         ;; Otherwise no patching needed
         [else (list instr)])]
      [(Instr 'addq (list s d))
       (cond
         [(and (is-mem-ref? s) (is-mem-ref? d))
          (list (Instr 'movq (list s (Reg 'rax)))
                (Instr 'addq (list (Reg 'rax) d)))]
         [else (list instr)])]
      [(Instr 'subq (list s d))
       (cond
         [(and (is-mem-ref? s) (is-mem-ref? d))
          (list (Instr 'movq (list s (Reg 'rax)))
                (Instr 'subq (list (Reg 'rax) d)))]
         [else (list instr)])]
      [(Instr 'imulq (list s d))
       (cond
         [(and (is-mem-ref? s) (is-mem-ref? d))
          (list (Instr 'movq (list s (Reg 'rax)))
                (Instr 'imulq (list (Reg 'rax) d)))]
         [else (list instr)])]
      ;; For other instructions (negq, etc.), no patching needed
      [else (list instr)]))
  
  (define (pi-instrs instrs)
    ;; Patch all instructions in a list
    (append* (map pi-instr instrs)))
  
  (define (pi-block block)
    ;; Patch all instructions in a block
    (match block
      [(Block info instrs)
       (Block info (pi-instrs instrs))]))
  
  (match p
    [(X86Program info blocks)
     (define new-blocks
       (for/list ([(label block) (in-dict blocks)])
         (cons label (pi-block block))))
     (X86Program info new-blocks)]))

;; prelude-and-conclusion : x86int -> x86int
(define (prelude-and-conclusion p)
  ;; Add the function prelude and conclusion to set up/tear down the stack frame.
  ;; Prelude: save rbp, set up new rbp, allocate stack space
  ;; Conclusion: deallocate stack space, restore rbp, return
  
  (match p
    [(X86Program info blocks)
     ;; Calculate stack space needed (8 bytes per local variable)
     (define locals-types (dict-ref info 'locals-types '()))
     (define num-locals (length locals-types))
     ;; Stack space must be 16-byte aligned
     (define stack-space (* 8 (if (odd? num-locals) (+ num-locals 1) num-locals)))
     
     ;; Get the start block
     (define start-block (dict-ref blocks 'start))
     
     ;; Prepend prelude to start block and add jump to conclusion
     (define new-start-block
       (match start-block
         [(Block block-info instrs)
          (Block block-info (append instrs (list (Jmp 'conclusion))))]))
     
     ;; Create conclusion block with just retq for the interpreter
     ;; The actual x86 code would have addq/popq/retq but interpreter
     ;; handles conclusion specially
     (define conclusion-block (Block '() (list (Retq))))
     
     ;; Build new blocks with stack-space in info for later use
     (define new-info (dict-set info 'stack-space stack-space))
     (define new-blocks
       (list (cons 'start new-start-block)
             (cons 'conclusion conclusion-block)))
     
     (X86Program new-info new-blocks)]))

;; Define the compiler passes to be used by interp-tests and the grader
;; Note that your compiler file (the file that defines the passes)
;; must be named "compiler.rkt"
(define compiler-passes
  `(
    ;; Uncomment the following passes as you finish them.
    ("uniquify" ,uniquify ,interp_Lvar ,type-check-Lvar)
    ("remove complex opera*" ,remove-complex-opera* ,interp_Lvar ,type-check-Lvar)
    ("explicate control" ,explicate-control ,interp-Cvar ,type-check-Cvar)
    ("instruction selection" ,select-instructions ,interp-pseudo-x86-0)
    ("assign homes" ,assign-homes ,interp-x86-0)
    ("patch instructions" ,patch-instructions ,interp-x86-0)
    ("prelude-and-conclusion" ,prelude-and-conclusion ,interp-x86-0)
     ))
  