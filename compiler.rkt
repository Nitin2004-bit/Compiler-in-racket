#lang racket
(require racket/set racket/stream)
(require racket/fixnum)
(require graph)
(require "multigraph.rkt")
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
;; shrink : Lwhile -> Lwhile
;; Removes 'and' and 'or' by translating them to 'if' expressions.
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (shrink-exp e)
  (match e
    [(Var x) (Var x)]
    [(Int n) (Int n)]
    [(Bool b) (Bool b)]
    [(Void) (Void)]
    [(GetBang x) (GetBang x)]
    [(Let x rhs body)
     (Let x (shrink-exp rhs) (shrink-exp body))]
    [(SetBang x rhs)
     (SetBang x (shrink-exp rhs))]
    [(Begin es body)
     (Begin (for/list ([e es]) (shrink-exp e))
            (shrink-exp body))]
    [(WhileLoop cnd body)
     (WhileLoop (shrink-exp cnd) (shrink-exp body))]
    [(If cnd thn els)
     (If (shrink-exp cnd) (shrink-exp thn) (shrink-exp els))]
    [(Prim 'and (list e1 e2))
     (If (shrink-exp e1) (shrink-exp e2) (Bool #f))]
    [(Prim 'or (list e1 e2))
     (If (shrink-exp e1) (Bool #t) (shrink-exp e2))]
    [(Prim op es)
     (Prim op (for/list ([e es]) (shrink-exp e)))]))

(define (shrink p)
  (match p
    [(Program info e) (Program info (shrink-exp e))]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; HW1 Passes
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (uniquify-exp env)
  (lambda (e)
    (match e
      [(Var x)
       (Var (dict-ref env x (lambda () (error 'uniquify-exp "unbound variable ~a" x))))]
      [(GetBang x)
       (GetBang (dict-ref env x (lambda () (error 'uniquify-exp "unbound variable ~a" x))))]
      [(Int n) (Int n)]
      [(Bool b) (Bool b)]
      [(Void) (Void)]
      [(If cnd thn els)
       (If ((uniquify-exp env) cnd)
           ((uniquify-exp env) thn)
           ((uniquify-exp env) els))]
      [(Let x e body)
       (let* ([x^ (gensym x)]
              [rhs ((uniquify-exp env) e)]
              [env^ (cons (cons x x^) env)]
              [body^ ((uniquify-exp env^) body)])
         (Let x^ rhs body^))]
            [(SetBang x rhs)
             (SetBang (dict-ref env x (lambda () (error 'uniquify-exp "unbound variable ~a" x)))
                ((uniquify-exp env) rhs))]
            [(Begin es body)
             (Begin (for/list ([e es]) ((uniquify-exp env) e))
                ((uniquify-exp env) body))]
            [(WhileLoop cnd body)
             (WhileLoop ((uniquify-exp env) cnd)
                  ((uniquify-exp env) body))]
      [(Prim op es)
       (Prim op (for/list ([e es]) ((uniquify-exp env) e)))])))

;; uniquify : Lvar -> Lvar
(define (uniquify p)
  (match p
    [(Program info e) (Program info ((uniquify-exp '()) e))]))

;; uncover-get! : Lwhile -> Lwhile
;; Replace uses of mutable variables with (GetBang x).
(define (uncover-get! p)
  (define (collect-set!-exp e)
    (match e
      [(Var _) (set)]
      [(Int _) (set)]
      [(Bool _) (set)]
      [(Void) (set)]
      [(GetBang _) (set)]
      [(Let _ rhs body)
       (set-union (collect-set!-exp rhs)
                  (collect-set!-exp body))]
      [(SetBang x rhs)
       (set-add (collect-set!-exp rhs) x)]
      [(Begin es body)
       (for/fold ([acc (collect-set!-exp body)]) ([e es])
         (set-union acc (collect-set!-exp e)))]
      [(WhileLoop cnd body)
       (set-union (collect-set!-exp cnd)
                  (collect-set!-exp body))]
      [(If cnd thn els)
       (set-union (collect-set!-exp cnd)
                  (collect-set!-exp thn)
                  (collect-set!-exp els))]
      [(Prim _ es)
       (for/fold ([acc (set)]) ([e es])
         (set-union acc (collect-set!-exp e)))]))

  (define (uncover-get!-exp mutable-vars e)
    (match e
      [(Var x)
       (if (set-member? mutable-vars x)
           (GetBang x)
           (Var x))]
      [(Int n) (Int n)]
      [(Bool b) (Bool b)]
      [(Void) (Void)]
      [(GetBang x) (GetBang x)]
      [(Let x rhs body)
       (Let x
            (uncover-get!-exp mutable-vars rhs)
            (uncover-get!-exp mutable-vars body))]
      [(SetBang x rhs)
       (SetBang x (uncover-get!-exp mutable-vars rhs))]
      [(Begin es body)
       (Begin (for/list ([e es]) (uncover-get!-exp mutable-vars e))
              (uncover-get!-exp mutable-vars body))]
      [(WhileLoop cnd body)
       (WhileLoop (uncover-get!-exp mutable-vars cnd)
                  (uncover-get!-exp mutable-vars body))]
      [(If cnd thn els)
       (If (uncover-get!-exp mutable-vars cnd)
           (uncover-get!-exp mutable-vars thn)
           (uncover-get!-exp mutable-vars els))]
      [(Prim op es)
       (Prim op (for/list ([e es]) (uncover-get!-exp mutable-vars e)))]))

  (match p
    [(Program info e)
     (define mutable-vars (collect-set!-exp e))
     (Program info (uncover-get!-exp mutable-vars e))]))

;; remove-complex-opera* : Lwhile -> LmonWhile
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
      [(Bool b) (Bool b)]
      [(Void) (Void)]
      [(Var x) (Var x)]
      [(GetBang x) (GetBang x)]
      [(Let x rhs body)
       (Let x (rco-exp rhs) (rco-exp body))]
      [(SetBang x rhs)
       (SetBang x (rco-exp rhs))]
      [(Begin es body)
       (Begin (for/list ([e es]) (rco-exp e))
              (rco-exp body))]
      [(WhileLoop cnd body)
       (WhileLoop (rco-exp cnd) (rco-exp body))]
      [(If cnd thn els)
       (If (rco-exp cnd) (rco-exp thn) (rco-exp els))]
      [(Prim op es)
       (define-values (as bindings)
         (for/fold ([args '()] [bs '()]) ([e es])
           (define-values (a b) (rco-atom e))
           (values (append args (list a)) (append bs b))))
       (insert-lets bindings (Prim op as))]))

  (define (rco-atom e)
    (match e
      [(Int n) (values (Int n) '())]
      [(Bool b) (values (Bool b) '())]
      [(Void) (values (Void) '())]
      [(Var x) (values (Var x) '())]
      [else
       (define tmp (gensym 'tmp))
       (define e^ (rco-exp e))
       (values (Var tmp) (list (cons tmp e^)))]))

  (match p
    [(Program info e) (Program info (rco-exp e))]))

;; explicate-control : Lwhile -> Cwhile
(define (explicate-control p)
  ;; Convert expressions into explicit control-flow tails and labeled blocks.
  (define blocks (make-hash))

  (define (mk-block tail)
    (match tail
      [(Goto l) (Goto l)]
      [else
       (define l (gensym 'block))
       (hash-set! blocks l tail)
       (Goto l)]))

  (define (explicate-tail e)
    (match e
      [(Int n) (Return (Int n))]
      [(Bool b) (Return (Bool b))]
      [(Void) (Return (Void))]
      [(Var x) (Return (Var x))]
      [(GetBang x) (Return (Var x))]
      [(Prim op es) (Return (Prim op es))]
      [(Let x rhs body)
       (explicate-assign rhs x (explicate-tail body))]
      [(SetBang x rhs)
       (explicate-assign rhs x (Return (Void)))]
      [(Begin es body)
       (for/fold ([tail (explicate-tail body)]) ([e (in-list (reverse es))])
         (explicate-effect e tail))]
      [(WhileLoop cnd body)
       (explicate-effect e (Return (Void)))]
      [(If cnd thn els)
       (explicate-pred cnd (explicate-tail thn) (explicate-tail els))]))

  (define (explicate-assign rhs x cont)
    (match rhs
      [(Int n) (Seq (Assign (Var x) (Int n)) cont)]
      [(Bool b) (Seq (Assign (Var x) (Bool b)) cont)]
      [(Void) (Seq (Assign (Var x) (Void)) cont)]
      [(Var y) (Seq (Assign (Var x) (Var y)) cont)]
      [(GetBang y) (Seq (Assign (Var x) (Var y)) cont)]
      [(Prim op es) (Seq (Assign (Var x) (Prim op es)) cont)]
      [(Let y rhs^ body)
       (explicate-assign rhs^ y (explicate-assign body x cont))]
      [(SetBang y rhs^)
       (explicate-assign rhs^ y
                        (Seq (Assign (Var x) (Void)) cont))]
      [(Begin es body)
       (for/fold ([tail (explicate-assign body x cont)])
                 ([e (in-list (reverse es))])
         (explicate-effect e tail))]
      [(WhileLoop cnd body)
       (explicate-effect rhs
                        (Seq (Assign (Var x) (Void)) cont))]
      [(If cnd thn els)
       (explicate-pred cnd
                      (explicate-assign thn x cont)
                      (explicate-assign els x cont))]))

  (define (explicate-effect e cont)
    (match e
      ;; Pure expressions can be dropped in effect position.
      [(Int _) cont]
      [(Bool _) cont]
      [(Var _) cont]
      [(GetBang _) cont]
      [(Void) cont]
      [(Prim 'read '()) (Seq (Prim 'read '()) cont)]
      [(Prim _ _) cont]
      [(Let x rhs body)
       (explicate-assign rhs x (explicate-effect body cont))]
      [(SetBang x rhs)
       (explicate-assign rhs x cont)]
      [(Begin es body)
       (for/fold ([tail (explicate-effect body cont)])
                 ([e (in-list (reverse es))])
         (explicate-effect e tail))]
      [(If cnd thn els)
       (explicate-pred cnd
                      (explicate-effect thn cont)
                      (explicate-effect els cont))]
      [(WhileLoop cnd body)
       (define loop (gensym 'loop))
       (define body-tail (explicate-effect body (Goto loop)))
       (define loop-tail (explicate-pred cnd body-tail cont))
       (hash-set! blocks loop loop-tail)
       (Goto loop)]))

  (define (explicate-pred cnd thn-tail els-tail)
    (match cnd
      [(Bool #t) thn-tail]
      [(Bool #f) els-tail]
      [(Var x)
       (IfStmt (Prim 'eq? (list (Var x) (Bool #t)))
               (mk-block thn-tail)
               (mk-block els-tail))]
      [(GetBang x)
       (IfStmt (Prim 'eq? (list (Var x) (Bool #t)))
               (mk-block thn-tail)
               (mk-block els-tail))]
      [(Begin es body)
       (for/fold ([tail (explicate-pred body thn-tail els-tail)])
                 ([e (in-list (reverse es))])
         (explicate-effect e tail))]
      [(Prim 'not (list e1))
       (explicate-pred e1 els-tail thn-tail)]
      [(Prim op es)
       #:when (memq op '(eq? < <= > >=))
       (IfStmt (Prim op es)
               (mk-block thn-tail)
               (mk-block els-tail))]
      [(If cnd^ thn^ els^)
       (explicate-pred cnd^
                      (explicate-pred thn^ thn-tail els-tail)
                      (explicate-pred els^ thn-tail els-tail))]
      [(Let x rhs body)
       (explicate-assign rhs x (explicate-pred body thn-tail els-tail))]
      [else
       (IfStmt (Prim 'eq? (list cnd (Bool #t)))
               (mk-block thn-tail)
               (mk-block els-tail))]))

  
  (match p
    [(Program info e)
     (define start-tail (explicate-tail e))
     (hash-set! blocks 'start start-tail)
     (CProgram info (hash->list blocks))]))





; select-instructions : Cwhile -> x86var
(define (select-instructions p)
  ;; Convert Cwhile (with explicit control flow) to pseudo-x86 with variables.
  ;; This pass translates operations to x86 instructions.
  
  (define (si-atm a)
    ;; Convert atoms to x86 operands
    (match a
      [(Int n) (Imm n)]
      [(Bool #t) (Imm 1)]
      [(Bool #f) (Imm 0)]
      [(Void) (Imm 0)]
      [(Var x) (Var x)]
      [else (error 'select-instructions "unexpected atom ~a" a)]))

  (define (cmp-op->cc op)
    (match op
      ['eq? 'e]
      ['< 'l]
      ['<= 'le]
      ['> 'g]
      ['>= 'ge]
      [else (error 'select-instructions "unexpected comparison op ~a" op)]))

  (define (si-assign d e)
    (match e
      [(Int n) (list (Instr 'movq (list (Imm n) d)))]
      [(Bool #t) (list (Instr 'movq (list (Imm 1) d)))]
      [(Bool #f) (list (Instr 'movq (list (Imm 0) d)))]
      [(Void) (list (Instr 'movq (list (Imm 0) d)))]
      [(Var y) (list (Instr 'movq (list (Var y) d)))]
      [(Prim 'read '())
       (list (Callq 'read_int 0)
             (Instr 'movq (list (Reg 'rax) d)))]
      [(Prim '+ (list e1 e2))
       (append (si-assign d e1)
               (list (Instr 'addq (list (si-atm e2) d))))]
      [(Prim '- (list e1))
       (append (si-assign d e1)
               (list (Instr 'negq (list d))))]
      [(Prim '- (list e1 e2))
       (append (si-assign d e1)
               (list (Instr 'subq (list (si-atm e2) d))))]
      [(Prim 'not (list e1))
       (append (si-assign d e1)
               (list (Instr 'xorq (list (Imm 1) d))))]
      [(Prim op (list e1 e2))
       #:when (memq op '(eq? < <= > >=))
       (list (Instr 'cmpq (list (si-atm e2) (si-atm e1)))
             (Instr 'set (list (cmp-op->cc op) (ByteReg 'al)))
             (Instr 'movzbq (list (ByteReg 'al) d)))]
      [else
       (list (Instr 'movq (list (si-atm e) d)))]))
  
  (define (si-tail t)
    (match t
      [(Return e)
       (si-assign (Reg 'rax) e)]
      [(Seq (Prim 'read '()) t)
       (append (list (Callq 'read_int 0))
               (si-tail t))]
      [(Seq (Assign (Var x) e) t)
       (append (si-assign (Var x) e)
               (si-tail t))]
      [(Goto l)
       (list (Jmp l))]
      [(IfStmt (Prim op (list e1 e2)) (Goto thn-label) (Goto els-label))
       #:when (memq op '(eq? < <= > >=))
       (list (Instr 'cmpq (list (si-atm e2) (si-atm e1)))
             (JmpIf (cmp-op->cc op) thn-label)
             (Jmp els-label))]
      [else (error 'select-instructions "unexpected tail ~a" t)]))
  
  (match p
    [(CProgram info blocks)
     ;; Process all blocks
     (define new-blocks
       (for/list ([(label tail) (in-dict blocks)])
         (cons label (Block '() (si-tail tail)))))
     (X86Program info new-blocks)]))


;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; uncover-live : x86var -> x86var
;; Computes live-after sets for each instruction and stores them in Block info.
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Extract locations (Var or Reg) from an argument
(define (locations-in-arg arg)
  (match arg
    [(Var x) (set (Var x))]
    [(Reg r) (set (Reg r))]
    [(Imm _) (set)]
    [(Deref reg _) (set (Reg reg))]
    [else (set)]))

;; Compute the set of locations read (R function) by an instruction
(define (read-locations instr)
  (match instr
    [(Instr 'movq (list s _))
     (locations-in-arg s)]
    [(Instr 'addq (list s d))
     (set-union (locations-in-arg s) (locations-in-arg d))]
    [(Instr 'subq (list s d))
     (set-union (locations-in-arg s) (locations-in-arg d))]
    [(Instr 'negq (list d))
     (locations-in-arg d)]
    [(Instr 'imulq (list s d))
     (set-union (locations-in-arg s) (locations-in-arg d))]
    [(Instr 'cmpq (list s1 s2))
     (set-union (locations-in-arg s1) (locations-in-arg s2))]
    [(Instr 'xorq (list s d))
     (set-union (locations-in-arg s) (locations-in-arg d))]
    [(Instr 'set (list _ d))
     (set)]  ; set only writes
    [(Instr 'movzbq (list s d))
     (locations-in-arg s)]
    [(Instr _ args)
     ;; Default: read all arguments
     (apply set-union (set) (map locations-in-arg args))]
    [(Callq target arity)
     ;; Read the first 'arity' argument registers
     (for/set ([i (in-range (min arity (vector-length arg-registers)))])
       (Reg (vector-ref arg-registers i)))]
    [(Jmp _) (set)]
    [(JmpIf _ _) (set)]
    [(Retq) (set (Reg 'rax))]  ; retq implicitly reads rax
    [else (set)]))

;; Compute the set of locations written (W function) by an instruction
(define (write-locations instr)
  (match instr
    [(Instr 'movq (list _ d))
     (locations-in-arg d)]
    [(Instr 'addq (list _ d))
     (locations-in-arg d)]
    [(Instr 'subq (list _ d))
     (locations-in-arg d)]
    [(Instr 'negq (list d))
     (locations-in-arg d)]
    [(Instr 'imulq (list _ d))
     (locations-in-arg d)]
    [(Instr 'cmpq _)
     (set)]  ; cmpq only modifies flags, not locations
    [(Instr 'xorq (list _ d))
     (locations-in-arg d)]
    [(Instr 'set (list _ d))
     (locations-in-arg d)]
    [(Instr 'movzbq (list _ d))
     (locations-in-arg d)]
    [(Instr _ (list _ ... d))
     ;; Default: write to last argument (destination)
     (locations-in-arg d)]
    [(Callq _ _)
     ;; callq writes to all caller-saved registers
     (for/set ([r caller-save])
       (Reg r))]
    [(Jmp _) (set)]
    [(JmpIf _ _) (set)]
    [(Retq) (set)]
    [else (set)]))

;; Compute live-after sets for a list of instructions
;; Returns a list of live-after sets (one per instruction)
;; The list is in the same order as the instructions
(define (uncover-live-instrs instrs initial-live-after)
  ;; Process instructions in reverse order
  (define (helper instrs-rev live-after acc)
    (match instrs-rev
      ['() (values acc live-after)]
      [(cons instr rest)
       ;; Current instruction's live-after is the previous live-after
       (define curr-live-after live-after)
       ;; Compute live-before: (live-after - W) ∪ R
       (define live-before
         (set-union (set-subtract live-after (write-locations instr))
                    (read-locations instr)))
       ;; Recurse with the rest of instructions
       (helper rest live-before (cons curr-live-after acc))]))
  (helper (reverse instrs) initial-live-after '()))

;; Compute successor labels from the block's terminating jump pattern
(define (block-successors instrs)
  (define rev (reverse instrs))
  (match rev
    [(cons (Jmp els-label) (cons (JmpIf _ thn-label) _))
     (set thn-label els-label)]
    [(cons (Jmp label) _) (set label)]
    [(cons (JmpIf _ label) _) (set label)]
    [else (set)]))

;; Generic worklist algorithm for dataflow analysis.
;; G is a directed graph, transfer maps (node,input) -> output,
;; and bottom/join define the analysis lattice.
(define (analyze_dataflow G transfer bottom join)
  (define mapping (make-hash))
  (for ([v (in-vertices G)])
    (dict-set! mapping v bottom))

  (define (enqueue-all wl vs)
    (append wl (for/list ([v vs]) v)))

  (define worklist
    (for/list ([v (in-vertices G)]) v))
  (define trans-G (transpose G))

  (let loop ([wl worklist])
    (cond
      [(null? wl) mapping]
      [else
       (define node (car wl))
       (define rest-wl (cdr wl))
       (define input
         (for/fold ([state bottom])
                   ([pred (in-neighbors trans-G node)])
           (join state (dict-ref mapping pred bottom))))
       (define output (transfer node input))
       (if (equal? output (dict-ref mapping node bottom))
           (loop rest-wl)
           (begin
             (dict-set! mapping node output)
             (loop (enqueue-all rest-wl (in-neighbors G node)))))])))

(define (blocks->cfg blocks)
  (define G (make-multigraph '()))
  (for ([(label _) (in-dict blocks)])
    (add-vertex! G label))
  (for ([(label block) (in-dict blocks)])
    (match block
      [(Block _ instrs)
       (for ([succ (in-set (block-successors instrs))])
         (add-directed-edge! G label succ))]))
  G)

;; Build a map label -> live-in set using fixed-point dataflow
(define (compute-live-in-map blocks)
  (define succ-map
    (for/hash ([(label block) (in-dict blocks)])
      (match block
        [(Block _ instrs)
         (values label (block-successors instrs))])))

  ;; Liveness is backward, so run forward analysis on transpose(CFG).
  (define cfg (blocks->cfg blocks))
  (define transposed-cfg (transpose cfg))

  (define (transfer label live-after)
    (match (dict-ref blocks label)
      [(Block _ instrs)
       (define-values (_lives live-before)
         (uncover-live-instrs instrs live-after))
       live-before]))

  (define live-in-map
    (analyze_dataflow transposed-cfg transfer (set) set-union))

  (values live-in-map succ-map))

;; uncover_live : x86var -> x86var
(define (uncover_live p)
  (match p
    [(X86Program info blocks)
     (define-values (live-in-map succ-map)
       (compute-live-in-map blocks))

     ;; Attach per-instruction live-after sets to every block.
     (define new-blocks
       (for/list ([(label block) (in-dict blocks)])
         (match block
           [(Block block-info instrs)
            (define succs (hash-ref succ-map label (set)))
            (define live-out
              (for/fold ([acc (set)]) ([s (in-set succs)])
                (set-union acc (hash-ref live-in-map s (set)))))
            (define-values (live-after-sets _live-in)
              (uncover-live-instrs instrs live-out))
            (define new-info (dict-set block-info 'lives live-after-sets))
            (cons label (Block new-info instrs))])))
     (X86Program info new-blocks)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; build-interference : x86var -> x86var
;; Builds interference graph and stores it in program info under 'conflicts.
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Add interference edges for an instruction given its live-after set
(define (add-interference-edges! graph instr live-after)
  (match instr
    ;; Special case: movq s, d - don't add edge between d and s
    [(Instr 'movq (list s d))
     (define d-locs (locations-in-arg d))
     (define s-locs (locations-in-arg s))
     (for ([d-loc d-locs])
       (for ([v live-after])
         (when (and (not (equal? v d-loc))
                    (not (set-member? s-locs v)))
           (add-edge! graph d-loc v))))]
    ;; General case: add edge between each written location and each live variable
    [else
     (define written (write-locations instr))
     (for ([d written])
       (for ([v live-after])
         (when (not (equal? v d))
           (add-edge! graph d v))))]))

;; Build interference graph for a block
(define (build-interference-block graph block)
  (match block
    [(Block info instrs)
     (define live-after-sets (dict-ref info 'lives '()))
     ;; Process each instruction with its corresponding live-after set
     (for ([instr instrs]
           [live-after live-after-sets])
       (add-interference-edges! graph instr live-after))]))

;; build_interference : x86var -> x86var
(define (build_interference p)
  (match p
    [(X86Program info blocks)
     ;; Create an undirected graph
     (define graph (undirected-graph '()))

     (define (add-location-vertex! loc)
       (match loc
         [(Var _) (add-vertex! graph loc)]
         [(Reg _) (add-vertex! graph loc)]
         [else (void)]))
     
     ;; Add all variables as vertices first
     (define locals-types (dict-ref info 'locals-types '()))
     (for ([var-type locals-types])
       (add-vertex! graph (Var (car var-type))))

     ;; Include machine registers as vertices (needed for precolored nodes).
     (for ([r (in-set registers)])
       (add-vertex! graph (Reg r)))

     ;; Include all currently-known live locations as vertices.
     (for ([(label block) (in-dict blocks)])
       (match block
         [(Block block-info _)
          (define live-after-sets (dict-ref block-info 'lives '()))
          (for ([live-after live-after-sets])
            (for ([loc live-after])
              (add-location-vertex! loc)))]))
     
     ;; Process each block to add interference edges
     (for ([(label block) (in-dict blocks)])
       (build-interference-block graph block))
     
     ;; Store the graph in the program info
     (define new-info (dict-set info 'conflicts graph))
     (X86Program new-info blocks)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; allocate-registers : x86var -> x86var
;; Performs graph coloring register allocation.
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Get the saturation of a variable (set of colors used by neighbors)
(define (saturation graph coloring var)
  (define neighbors (get-neighbors graph var))
  (for/set ([n neighbors]
            #:when (hash-has-key? coloring n))
    (hash-ref coloring n)))

;; Find the lowest available color not in the saturation set
(define (lowest-available-color sat)
  (let loop ([c 0])
    (if (set-member? sat c)
        (loop (+ c 1))
        c)))

;; Select the next variable to color (highest saturation, then highest degree)
(define (select-next-var graph coloring uncolored)
  (define (compare v1 v2)
    (define sat1 (set-count (saturation graph coloring v1)))
    (define sat2 (set-count (saturation graph coloring v2)))
    (cond [(> sat1 sat2) v1]
          [(< sat1 sat2) v2]
          [else
           ;; Tie-break by degree
           (define deg1 (length (get-neighbors graph v1)))
           (define deg2 (length (get-neighbors graph v2)))
           (if (>= deg1 deg2) v1 v2)]))
  (for/fold ([best (set-first uncolored)])
            ([v (in-set uncolored)])
    (compare best v)))

;; Perform graph coloring
(define (color-graph graph vars)
  ;; Start with registers pre-colored (negative or their index)
  (define initial-coloring
    (for/hash ([v (get-vertices graph)]
               #:when (Reg? v))
      (values v (register->color (Reg-name v)))))
  
  ;; Color only variables (Var nodes)
  (define uncolored (list->set (filter Var? (get-vertices graph))))
  
  (let loop ([coloring initial-coloring]
             [remaining uncolored])
    (if (set-empty? remaining)
        coloring
        (let* ([var (select-next-var graph coloring remaining)]
               [sat (saturation graph coloring var)]
               [color (lowest-available-color sat)])
          (loop (hash-set coloring var color)
                (set-remove remaining var))))))

;; Convert a color to a home (register or stack location)
(define (color->home color num-used-callee)
  (define num-regs (num-registers-for-alloc))
  (if (< color num-regs)
      (Reg (color->register color))
      ;; Spill to stack
      (Deref 'rbp (- (* (+ (- color num-regs) 1) 8)))))

;; Apply homes to an argument
(define (apply-homes home-map a)
  (match a
    [(Var x)
     (hash-ref home-map (Var x) (lambda ()
       (error 'allocate_registers "variable not in home-map: ~a" x)))]
    [(Imm n) (Imm n)]
    [(Reg r) (Reg r)]
    [(Deref reg off) (Deref reg off)]
    [else a]))

;; Apply homes to an instruction
(define (apply-homes-instr home-map instr)
  (match instr
    [(Instr name args)
     (Instr name (map (lambda (a) (apply-homes home-map a)) args))]
    [else instr]))

;; Apply homes to a block
(define (apply-homes-block home-map block)
  (match block
    [(Block info instrs)
     (Block info (map (lambda (i) (apply-homes-instr home-map i)) instrs))]))

;; allocate_registers : x86var -> x86var
(define (allocate_registers p)
  (match p
    [(X86Program info blocks)
     ;; Get the interference graph
     (define graph (dict-ref info 'conflicts))
     (define locals-types (dict-ref info 'locals-types '()))
     (define vars (map (lambda (vt) (Var (car vt))) locals-types))
     
     ;; Perform graph coloring
     (define coloring (color-graph graph vars))
     
     ;; Find maximum color used to determine stack space
     (define max-color
       (for/fold ([m -1])
                 ([(v c) (in-hash coloring)]
                  #:when (Var? v))
         (max m c)))
     
     ;; Calculate number of spilled variables
     (define num-regs (num-registers-for-alloc))
     (define num-spilled (max 0 (- (+ max-color 1) num-regs)))
     
     ;; Build home-map from coloring
     (define home-map
       (for/hash ([(v c) (in-hash coloring)]
                  #:when (Var? v))
         (values v (color->home c num-spilled))))
     
     ;; Count used callee-saved registers for later
     (define used-callee
       (for/fold ([acc (set)])
                 ([(v c) (in-hash coloring)]
                  #:when (and (Var? v) (< c num-regs)))
         (define reg (color->register c))
         (if (set-member? callee-save reg)
             (set-add acc reg)
             acc)))
     
     ;; Apply homes to all blocks
     (define new-blocks
       (for/list ([(label block) (in-dict blocks)])
         (cons label (apply-homes-block home-map block))))
     
     ;; Update info with used callee-save registers and stack space info
     (define new-info 
       (dict-set* info 
                  'used-callee used-callee
                  'num-spilled num-spilled))
     
     (X86Program new-info new-blocks)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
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
         ;; Trivial move: delete it
         [(equal? s d) '()]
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
      [(Instr 'cmpq (list s d))
       (cond
         ;; cmpq requires destination to be non-immediate
         [(Imm? d)
          (list (Instr 'movq (list d (Reg 'rax)))
            (Instr 'cmpq (list s (Reg 'rax))))]
         ;; cmpq cannot use two memory operands
         [(and (is-mem-ref? s) (is-mem-ref? d))
          (list (Instr 'movq (list s (Reg 'rax)))
            (Instr 'cmpq (list (Reg 'rax) d)))]
         [else (list instr)])]
      [(Instr 'movzbq (list s d))
       (cond
         ;; movzbq writes into a register; if destination is memory, go via rax.
         [(is-mem-ref? d)
          (list (Instr 'movzbq (list s (Reg 'rax)))
            (Instr 'movq (list (Reg 'rax) d)))]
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
  ;; Add top-level entry/conclusion blocks while preserving the existing CFG.
  ;; The interpreter starts at 'start, while emitted x86 uses 'main.
  ;; Any block that falls through (e.g., translated Return blocks) is
  ;; redirected to 'conclusion to make control flow explicit.
  
  (match p
    [(X86Program info blocks)
     ;; Calculate stack space needed (8 bytes per spilled variable)
     ;; If using register allocation, use num-spilled; otherwise use locals-types
     (define num-spilled (dict-ref info 'num-spilled #f))
     (define num-locals 
       (if num-spilled 
           num-spilled
           (length (dict-ref info 'locals-types '()))))
     
     ;; Stack space must be 16-byte aligned
     (define stack-space (* 8 (if (odd? num-locals) (+ num-locals 1) num-locals)))

     ;; Blocks that do not end in an explicit control transfer should
     ;; jump to conclusion.
     (define (terminated? instrs)
       (match (reverse instrs)
         [(cons (or (Jmp _) (JmpIf _ _) (Retq)) _) #t]
         [else #f]))

     (define patched-blocks
       (for/list ([(label block) (in-dict blocks)])
         (match block
           [(Block block-info instrs)
            (define instrs^
              (if (or (eq? label 'conclusion) (terminated? instrs))
                  instrs
                  (append instrs (list (Jmp 'conclusion)))))
            (cons label (Block block-info instrs^))])))

     ;; Native x86 entry sets up frame/stack, then calls start.
     ;; Interpreter still begins at 'start and ignores this block.
     (define main-block
       (Block '()
          (append
           (list (Instr 'movq (list (Reg 'rsp) (Reg 'rbp))))
           (if (> stack-space 0)
             (list (Instr 'subq (list (Imm stack-space) (Reg 'rsp))))
             '())
           (list (Callq 'start 0))
           (if (> stack-space 0)
             (list (Instr 'addq (list (Imm stack-space) (Reg 'rsp))))
             '())
           (list (Retq)))))
     (define conclusion-block (Block '() (list (Retq))))

     (define blocks-no-main
       (filter (lambda (lb) (not (eq? (car lb) 'main))) patched-blocks))
     (define blocks-no-conclusion
       (filter (lambda (lb) (not (eq? (car lb) 'conclusion))) blocks-no-main))

     ;; Build new blocks with stack-space in info for later use.
     (define new-info (dict-set info 'stack-space stack-space))
     (define new-blocks
       (append (list (cons 'main main-block))
               blocks-no-conclusion
               (list (cons 'conclusion conclusion-block))))
     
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
    ("uncover live" ,uncover_live ,interp-pseudo-x86-0)
    ("build interference" ,build_interference ,interp-pseudo-x86-0)
    ("allocate registers" ,allocate_registers ,interp-x86-0)
    ("patch instructions" ,patch-instructions ,interp-x86-0)
    ("prelude-and-conclusion" ,prelude-and-conclusion ,interp-x86-0)
     ))
  