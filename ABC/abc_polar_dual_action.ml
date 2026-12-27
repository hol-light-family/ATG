(* ========================================================================= *)
(* Lowering operators: an action of a polynomial ring on a polynomial space  *)
(* by commuting operators, the pairing (u,x) |-> constant term of a u x,     *)
(* the lowering condition for a weight, the perfect pairing criterion on     *)
(* a truncated range of weights, intertwining, and graded pairing lemmas.    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials, linear maps, pairings as in ABC/abc_polar_dual_pairing.ml; *)
(*   the weighted support predicates are abc_witt_deg, abc_witt_low,         *)
(*   abc_witt_homog of ABC/abc_witt_weight.ml (real weights).                *)
(* - An action is the predicate abc_polar_action k vs ws a, with two         *)
(*   variable sets: a u is a linear endomorphism of the polynomials on ws    *)
(*   for u a polynomial on vs, a (poly_const k c) is scalar multiplication,  *)
(*   a is additive and multiplicative. The action of the polynomials on vs   *)
(*   on themselves is the case ws = vs; ABC_POLAR_INTERTWINE is about two    *)
(*   actions, on the polynomials on ws1 and on ws2.                          *)
(* - The pairing is abc_polar_action_pair a u x = a u x monomial_1 (the      *)
(*   constant term; it needs no ring argument).                              *)
(* - The lowering condition is abc_polar_action_lowers k vs a w (for         *)
(*   generators i IN vs and polynomials g on vs).                            *)
(* - abc_polar_through k vs w d is the restricted support of the             *)
(*   multi-indices of weight at most d.                                      *)
(* - The typing hypotheses (actions, bilinearity, carriers) are explicit;    *)
(*   finiteness of the variables is FINITE vs; the conditions on the         *)
(*   variables are for i IN vs.                                              *)
(* - ABC_POLAR_ACTION_LOWERS_DEG is used in ABC/abc_polar_dual_transfer.ml.  *)
(* - Proof of ABC_POLAR_ACTION_EXISTS_OF_COMMUTE: the canonical linear maps  *)
(*   (zero outside the polynomials) commuting with every canonical linear    *)
(*   map that commutes with all op i form a commutative HOL ring under       *)
(*   addition and composition (the double commutant, ABC_POLAR_DCOMM_RING    *)
(*   and ABC_POLAR_ENDO_RING, built with ABC_POLAR_RING_MAKE); the action    *)
(*   is poly_extend into that ring.                                          *)
(* - Internal lemmas: ABC_POLAR_ACTION_IN, _ADD, _MUL, _LINEAR, _ONE, _ZERO, *)
(*   _SUM (additivity over finite sums of the first argument),               *)
(*   ABC_POLAR_ACTION_PAIR_BILINEAR, ABC_POLAR_ACTION_LOWERS_MONO (lowering  *)
(*   on monomials), ABC_POLAR_LOW_ZERO_OF_NONNEG,                            *)
(*   ABC_POLAR_WEIGHT_INDUCTION_ALL, ABC_POLAR_DEG_IN_THROUGH,               *)
(*   ABC_POLAR_THROUGH_DEG, ABC_POLAR_MONO_IN_THROUGH,                       *)
(*   ABC_POLAR_THROUGH_FINITE (abc_polar_through is the restricted support   *)
(*   of a finite set of multi-indices when vs is finite and the weights are  *)
(*   positive), ABC_POLAR_SMUL_MONO_IN, ABC_POLAR_SUPPORT_FACTS; for         *)
(*   ABC_POLAR_ACTION_EXISTS_OF_COMMUTE: ABC_POLAR_RING_MAKE,                *)
(*   ABC_POLAR_LINEAR_IN, _NEG, _CANON, _ZERO_MAP, _ID, _NEG_MAP, _ADD_MAP,  *)
(*   _COMPOSE, _SMUL_MAP, ABC_POLAR_POLY_RING_NEG, ABC_POLAR_POLY_NEG_ADD,   *)
(*   _NEG_SMUL, _ADD_SYM, _ADD_ASSOC, _ADD_LZERO, _ADD_LNEG,                 *)
(*   ABC_POLAR_RING_ADD4, ABC_POLAR_SMUL_ADD, _MUL, _ONE, _ZERO,             *)
(*   ABC_POLAR_DCOMM_RING and ABC_POLAR_ENDO_RING.                           *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 59 of the 60 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_homogeneous.ml";;
needs "ABC/abc_polar_dual_pairing.ml";;
needs "ABC/abc_witt_weights_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Actions (with two variable sets).                                         *)
(* ------------------------------------------------------------------------- *)

let abc_polar_action = new_definition
 `abc_polar_action (k:K ring) (vs:V->bool) (ws:W->bool)
     (a:((V->num)->K)->((W->num)->K)->((W->num)->K)) <=>
        (!u. u IN ring_carrier(poly_ring k vs)
             ==> abc_polar_poly_linear k ws ws (a u)) /\
        (!c x. c IN ring_carrier k /\ x IN ring_carrier(poly_ring k ws)
               ==> a (poly_const k c) x = poly_mul k (poly_const k c) x) /\
        (!u v x. u IN ring_carrier(poly_ring k vs) /\
                 v IN ring_carrier(poly_ring k vs) /\
                 x IN ring_carrier(poly_ring k ws)
                 ==> a (poly_add k u v) x = poly_add k (a u x) (a v x)) /\
        (!u v x. u IN ring_carrier(poly_ring k vs) /\
                 v IN ring_carrier(poly_ring k vs) /\
                 x IN ring_carrier(poly_ring k ws)
                 ==> a (poly_mul k u v) x = a u (a v x))`;;

let ABC_POLAR_RING_MAKE = prove
 (`!(s:A->bool) z w n a m.
        z IN s /\ w IN s /\
        (!x. x IN s ==> n x IN s) /\
        (!x y. x IN s /\ y IN s ==> a x y IN s) /\
        (!x y. x IN s /\ y IN s ==> m x y IN s) /\
        (!x y. x IN s /\ y IN s ==> a x y = a y x) /\
        (!x y u. x IN s /\ y IN s /\ u IN s ==> a x (a y u) = a (a x y) u) /\
        (!x. x IN s ==> a z x = x) /\
        (!x. x IN s ==> a (n x) x = z) /\
        (!x y. x IN s /\ y IN s ==> m x y = m y x) /\
        (!x y u. x IN s /\ y IN s /\ u IN s ==> m x (m y u) = m (m x y) u) /\
        (!x. x IN s ==> m w x = x) /\
        (!x y u. x IN s /\ y IN s /\ u IN s
                 ==> m x (a y u) = a (m x y) (m x u))
        ==> ring_carrier(ring(s,z,w,n,a,m)) = s /\
            ring_0(ring(s,z,w,n,a,m)) = z /\
            ring_1(ring(s,z,w,n,a,m)) = w /\
            ring_neg(ring(s,z,w,n,a,m)) = n /\
            ring_add(ring(s,z,w,n,a,m)) = a /\
            ring_mul(ring(s,z,w,n,a,m)) = m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE(ISPEC
   `(s:A->bool,z:A,w:A,n:A->A,a:A->A->A,m:A->A->A)` (CONJUNCT2 ring_tybij)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SIMP_TAC[ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul]);;

let ABC_POLAR_LINEAR_IN = prove
 (`!(k:K ring) (vs:V->bool) L x.
        abc_polar_poly_linear k vs vs L /\ x IN ring_carrier(poly_ring k vs)
        ==> L x IN ring_carrier(poly_ring k vs)`,
  SIMP_TAC[abc_polar_poly_linear]);;

let ABC_POLAR_LINEAR_NEG = prove
 (`!(k:K ring) (vs:V->bool) L x.
        abc_polar_poly_linear k vs vs L /\ x IN ring_carrier(poly_ring k vs)
        ==> L (poly_neg k x) = poly_neg k (L x)`,
  ASM_SMT_TAC[abc_polar_poly_linear; ABC_POLAR_POLY_NEG_CMUL; RING_NEG; RING_1]);;

let ABC_POLAR_LINEAR_CANON = prove
 (`!(k:K ring) (vs:V->bool) L.
        abc_polar_poly_linear k vs vs L
        ==> abc_polar_poly_linear k vs vs
              (\x. if x IN ring_carrier(poly_ring k vs) then L x else poly_0 k)`,
  ASM_SMT_TAC[abc_polar_poly_linear; ABC_POLAR_POLY_CLOSED]);;

let ABC_POLAR_LINEAR_ZERO_MAP = prove
 (`!(k:K ring) (vs:V->bool).
        abc_polar_poly_linear k vs vs (\x. poly_0 k)`,
  REWRITE_TAC[abc_polar_poly_linear; ABC_POLAR_POLY_CLOSED; ABC_POLAR_POLY_ADD_0] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM(ISPECL [`k:K ring`; `vs:V->bool`] ABC_POLAR_POLY_RING_MUL);
    GSYM(ISPECL [`k:K ring`; `vs:V->bool`] ABC_POLAR_POLY_RING_0); RING_MUL_RZERO;
    ABC_POLAR_POLY_CLOSED]);;

let ABC_POLAR_LINEAR_ID = prove
 (`!(k:K ring) (vs:V->bool). abc_polar_poly_linear k vs vs (\x. x)`,
  SIMP_TAC[abc_polar_poly_linear]);;

let ABC_POLAR_POLY_RING_NEG = prove
 (`!(r:A ring) (s:V->bool). ring_neg(poly_ring r s) = poly_neg r`,
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let ABC_POLAR_POLY_NEG_ADD = prove
 (`!(k:K ring) (vs:V->bool) x y.
        x IN ring_carrier(poly_ring k vs) /\ y IN ring_carrier(poly_ring k vs)
        ==> poly_neg k (poly_add k x y) = poly_add k (poly_neg k x) (poly_neg k y)`,
  ASM_SMT_TAC[RING_NEG_ADD; ABC_POLAR_POLY_RING_NEG; ABC_POLAR_POLY_RING_ADD]);;

let ABC_POLAR_POLY_NEG_SMUL = prove
 (`!(k:K ring) (vs:V->bool) c x.
        c IN ring_carrier k /\ x IN ring_carrier(poly_ring k vs)
        ==> poly_neg k (poly_mul k (poly_const k c) x) =
            poly_mul k (poly_const k c) (poly_neg k x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (k:K ring) (vs:V->bool)`; `poly_const k (c:K):(V->num)->K`;
                 `x:(V->num)->K`] RING_MUL_RNEG) THEN
  ASM_SIMP_TAC[ABC_POLAR_POLY_RING_NEG; ABC_POLAR_POLY_RING_MUL; ABC_POLAR_POLY_CLOSED]);;

let ABC_POLAR_LINEAR_NEG_MAP = prove
 (`!(k:K ring) (vs:V->bool) L.
        abc_polar_poly_linear k vs vs L
        ==> abc_polar_poly_linear k vs vs (\x. poly_neg k (L x))`,
  ASM_SMT_TAC[abc_polar_poly_linear; ABC_POLAR_POLY_CLOSED; ABC_POLAR_POLY_NEG_ADD;
    ABC_POLAR_POLY_NEG_SMUL]);;

let ABC_POLAR_RING_ADD4 = prove
 (`!(r:A ring) a b c d.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_add r (ring_add r a b) (ring_add r c d) =
            ring_add r (ring_add r a c) (ring_add r b d)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let ABC_POLAR_LINEAR_ADD_MAP = prove
 (`!(k:K ring) (vs:V->bool) L M.
        abc_polar_poly_linear k vs vs L /\ abc_polar_poly_linear k vs vs M
        ==> abc_polar_poly_linear k vs vs (\x. poly_add k (L x) (M x))`,
  REWRITE_TAC[abc_polar_poly_linear] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; GSYM(ISPECL [`k:K ring`;
    `vs:V->bool`] ABC_POLAR_POLY_RING_ADD); GSYM(ISPECL [`k:K ring`;
    `vs:V->bool`] ABC_POLAR_POLY_RING_MUL)] THEN
  ASM_SIMP_TAC[ABC_POLAR_RING_ADD4; RING_ADD_LDISTRIB; POLY_CONST]);;

let ABC_POLAR_LINEAR_COMPOSE = prove
 (`!(k:K ring) (vs:V->bool) L M.
        abc_polar_poly_linear k vs vs L /\ abc_polar_poly_linear k vs vs M
        ==> abc_polar_poly_linear k vs vs (\x. L (M x))`,
  ASM_SMT_TAC[abc_polar_poly_linear]);;

let ABC_POLAR_LINEAR_SMUL_MAP = prove
 (`!(k:K ring) (vs:V->bool) c.
        c IN ring_carrier k
        ==> abc_polar_poly_linear k vs vs (\x. poly_mul k (poly_const k c) x)`,
  REWRITE_TAC[abc_polar_poly_linear] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; GSYM(ISPECL [`k:K ring`;
    `vs:V->bool`] ABC_POLAR_POLY_RING_ADD); GSYM(ISPECL [`k:K ring`;
    `vs:V->bool`] ABC_POLAR_POLY_RING_MUL)] THEN
  ASM_SMT_TAC[RING_ADD_LDISTRIB; POLY_CONST; RING_MUL_AC]);;

let ABC_POLAR_POLY_ADD_SYM = prove
 (`!(k:K ring) (vs:V->bool) x y.
        x IN ring_carrier(poly_ring k vs) /\ y IN ring_carrier(poly_ring k vs)
        ==> poly_add k x y = poly_add k y x`,
  ASM_SMT_TAC[RING_ADD_SYM; ABC_POLAR_POLY_RING_ADD]);;

let ABC_POLAR_POLY_ADD_ASSOC = prove
 (`!(k:K ring) (vs:V->bool) x y z.
        x IN ring_carrier(poly_ring k vs) /\ y IN ring_carrier(poly_ring k vs) /\
        z IN ring_carrier(poly_ring k vs)
        ==> poly_add k x (poly_add k y z) = poly_add k (poly_add k x y) z`,
  ASM_SMT_TAC[RING_ADD_ASSOC; ABC_POLAR_POLY_RING_ADD]);;

let ABC_POLAR_POLY_ADD_LZERO = prove
 (`!(k:K ring) (vs:V->bool) x.
        x IN ring_carrier(poly_ring k vs) ==> poly_add k (poly_0 k) x = x`,
  ASM_SMT_TAC[RING_ADD_LZERO; ABC_POLAR_POLY_RING_ADD; ABC_POLAR_POLY_RING_0]);;

let ABC_POLAR_POLY_ADD_LNEG = prove
 (`!(k:K ring) (vs:V->bool) x.
        x IN ring_carrier(poly_ring k vs)
        ==> poly_add k (poly_neg k x) x = poly_0 k`,
  ASM_SMT_TAC[RING_ADD_LNEG; ABC_POLAR_POLY_RING_ADD; ABC_POLAR_POLY_RING_0;
    ABC_POLAR_POLY_RING_NEG]);;

let ABC_POLAR_DCOMM_RING = prove
 (`!(k:K ring) (vs:V->bool) (Q:(((V->num)->K)->((V->num)->K))->bool).
        (!U. U IN Q
             ==> abc_polar_poly_linear k vs vs U /\
                 (!x. ~(x IN ring_carrier(poly_ring k vs)) ==> U x = poly_0 k)) /\
        {L | (abc_polar_poly_linear k vs vs L /\
              (!x. ~(x IN ring_carrier(poly_ring k vs)) ==> L x = poly_0 k)) /\
             (!U x. U IN Q /\ x IN ring_carrier(poly_ring k vs)
                    ==> L (U x) = U (L x))} SUBSET Q
        ==> let D = {L | (abc_polar_poly_linear k vs vs L /\
                          (!x. ~(x IN ring_carrier(poly_ring k vs))
                               ==> L x = poly_0 k)) /\
                         (!U x. U IN Q /\ x IN ring_carrier(poly_ring k vs)
                                ==> L (U x) = U (L x))}
            and zz = (\x:(V->num)->K. poly_0 k)
            and ww = (\x. if x IN ring_carrier(poly_ring k vs) then x
                          else poly_0 k)
            and nn = (\L x. if x IN ring_carrier(poly_ring k vs)
                            then poly_neg k (L x) else poly_0 k)
            and aa = (\L M x. if x IN ring_carrier(poly_ring k vs)
                              then poly_add k (L x) (M x) else poly_0 k)
            and mm = (\L M (x:(V->num)->K). L (M x):(V->num)->K) in
            ring_carrier(ring(D,zz,ww,nn,aa,mm)) = D /\
            ring_0(ring(D,zz,ww,nn,aa,mm)) = zz /\
            ring_1(ring(D,zz,ww,nn,aa,mm)) = ww /\
            ring_neg(ring(D,zz,ww,nn,aa,mm)) = nn /\
            ring_add(ring(D,zz,ww,nn,aa,mm)) = aa /\
            ring_mul(ring(D,zz,ww,nn,aa,mm)) = mm`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "Q" o CONJUNCT1 o REWRITE_RULE
     [TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM])
   (LABEL_TAC "DQ")) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC ABC_POLAR_RING_MAKE THEN REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `!U x. U IN Q /\ x IN ring_carrier(poly_ring k vs)
                     ==> U x IN ring_carrier(poly_ring (k:K ring) (vs:V->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_LINEAR_IN];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_LINEAR_ZERO_MAP; ABC_POLAR_POLY_LINEAR_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_LINEAR_CANON; ABC_POLAR_LINEAR_ID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_LINEAR_CANON; ABC_POLAR_LINEAR_NEG_MAP; ABC_POLAR_LINEAR_NEG];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`L:((V->num)->K)->((V->num)->K)`; `M:((V->num)->K)->((V->num)->K)`] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC `\x:(V->num)->K. poly_add k ((L:((V->num)->K)->((V->num)->K)) x)
                                   ((M:((V->num)->K)->((V->num)->K)) x)`
      (ISPECL [`k:K ring`; `vs:V->bool`] ABC_POLAR_LINEAR_CANON)) THEN
    ASM_SIMP_TAC[ABC_POLAR_LINEAR_ADD_MAP] THEN ASM_SMT_TAC[abc_polar_poly_linear];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_LINEAR_COMPOSE; ABC_POLAR_POLY_LINEAR_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!L:((V->num)->K)->((V->num)->K) x.
        abc_polar_poly_linear k vs vs L /\
        (!x. ~(x IN ring_carrier(poly_ring k vs)) ==> L x = poly_0 k)
        ==> L x IN ring_carrier(poly_ring k vs)`
  (LABEL_TAC "canin") THENL
   [ASM_SMT_TAC[ABC_POLAR_LINEAR_IN; ABC_POLAR_POLY_CLOSED];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `q:(V->num)->K` THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC th THEN EXISTS_TAC `vs:V->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC])
   [ABC_POLAR_POLY_ADD_SYM; ABC_POLAR_POLY_ADD_ASSOC;
    ABC_POLAR_POLY_ADD_LZERO; ABC_POLAR_POLY_ADD_LNEG] THEN
  ASM_SMT_TAC[abc_polar_poly_linear; ABC_POLAR_POLY_LINEAR_0]);;

let ABC_POLAR_ENDO_RING = prove
 (`!(k:K ring) (vs:V->bool) (op:V->((V->num)->K)->((V->num)->K)).
        (!i. i IN vs ==> abc_polar_poly_linear k vs vs (op i)) /\
        (!i j x. i IN vs /\ j IN vs /\ x IN ring_carrier(poly_ring k vs)
                 ==> op i (op j x) = op j (op i x))
        ==> ?R:(((V->num)->K)->((V->num)->K))ring.
              (!L. L IN ring_carrier R
                   ==> abc_polar_poly_linear k vs vs L /\
                       !x. ~(x IN ring_carrier(poly_ring k vs)) ==> L x = poly_0 k) /\
              ring_0 R = (\x. poly_0 k) /\
              ring_1 R = (\x. if x IN ring_carrier(poly_ring k vs) then x
                              else poly_0 k) /\
              ring_add R = (\L M x. if x IN ring_carrier(poly_ring k vs)
                                    then poly_add k (L x) (M x) else poly_0 k) /\
              ring_mul R = (\L M x. L (M x)) /\
              (!c. c IN ring_carrier k
                   ==> (\x. if x IN ring_carrier(poly_ring k vs)
                            then poly_mul k (poly_const k c) x else poly_0 k)
                       IN ring_carrier R) /\
              (!i. i IN vs
                   ==> (\x. if x IN ring_carrier(poly_ring k vs) then op i x
                            else poly_0 k) IN ring_carrier R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`;
   `{U | (abc_polar_poly_linear k vs vs U /\
          (!x. ~(x IN ring_carrier(poly_ring k vs)) ==> U x = poly_0 k)) /\
         (!i x. i IN vs /\ x IN ring_carrier(poly_ring k vs)
                ==> U ((op:V->((V->num)->K)->((V->num)->K)) i x) = op i (U x))}`]
   ABC_POLAR_DCOMM_RING) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `L:((V->num)->K)->((V->num)->K)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
   [`\x. if x IN ring_carrier(poly_ring k vs)
         then (op:V->((V->num)->K)->((V->num)->K)) i x else poly_0 k`;
    `x:(V->num)->K`]) THEN
    ASM_SMT_TAC[ABC_POLAR_LINEAR_IN; ABC_POLAR_LINEAR_CANON];
    ALL_TAC] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV let_CONV)) THEN
  DISCH_THEN(fun th -> EXISTS_TAC (rand(lhand(concl(CONJUNCT1 th)))) THEN
                       REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_LINEAR_CANON; ABC_POLAR_LINEAR_SMUL_MAP; abc_polar_poly_linear];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_POLAR_LINEAR_CANON; ABC_POLAR_LINEAR_IN]);;

let ABC_POLAR_SMUL_ADD = prove
 (`!(k:K ring) (vs:V->bool) c d x.
        c IN ring_carrier k /\ d IN ring_carrier k /\
        x IN ring_carrier(poly_ring k vs)
        ==> poly_mul k (poly_const k (ring_add k c d)) x =
            poly_add k (poly_mul k (poly_const k c) x)
                       (poly_mul k (poly_const k d) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`] RING_HOMOMORPHISM_POLY_CONST) THEN
  REWRITE_TAC[ring_homomorphism] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:K`; `d:K`] o CONJUNCT1 o CONJUNCT2 o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM(ISPECL [`k:K ring`; `vs:V->bool`] ABC_POLAR_POLY_RING_ADD);
              GSYM(ISPECL [`k:K ring`; `vs:V->bool`] ABC_POLAR_POLY_RING_MUL)] THEN
  MATCH_MP_TAC RING_ADD_RDISTRIB THEN ASM_SIMP_TAC[POLY_CONST]);;

let ABC_POLAR_SMUL_MUL = prove
 (`!(k:K ring) (vs:V->bool) c d x.
        c IN ring_carrier k /\ d IN ring_carrier k /\
        x IN ring_carrier(poly_ring k vs)
        ==> poly_mul k (poly_const k (ring_mul k c d)) x =
            poly_mul k (poly_const k c) (poly_mul k (poly_const k d) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`] RING_HOMOMORPHISM_POLY_CONST) THEN
  REWRITE_TAC[ring_homomorphism] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:K`; `d:K`] o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM(ISPECL [`k:K ring`; `vs:V->bool`] ABC_POLAR_POLY_RING_MUL)] THEN
  ASM_SMT_TAC[RING_MUL_ASSOC; POLY_CONST]);;

let ABC_POLAR_SMUL_ONE = prove
 (`!(k:K ring) (vs:V->bool) x.
        x IN ring_carrier(poly_ring k vs)
        ==> poly_mul k (poly_const k (ring_1 k)) x = x`,
  ASM_SMT_TAC[poly_1; ABC_POLAR_POLY_RING_MUL; ABC_POLAR_POLY_RING_1; RING_MUL_LID]);;

let ABC_POLAR_SMUL_ZERO = prove
 (`!(k:K ring) c.
        c IN ring_carrier k
        ==> poly_mul k (poly_const k c) (poly_0 k:(V->num)->K) = poly_0 k`,
  ASM_SMT_TAC[ABC_POLAR_POLY_RING_MUL; ABC_POLAR_POLY_RING_0; RING_MUL_RZERO; POLY_CONST]);;

let ABC_POLAR_ACTION_EXISTS_OF_COMMUTE = prove
 (`!(k:K ring) (vs:V->bool) (op:V->((V->num)->K)->((V->num)->K)).
        field k /\
        (!i. i IN vs ==> abc_polar_poly_linear k vs vs (op i)) /\
        (!i j x. i IN vs /\ j IN vs /\ x IN ring_carrier(poly_ring k vs)
                 ==> op i (op j x) = op j (op i x))
        ==> ?a. abc_polar_action k vs vs a /\
                !i x. i IN vs /\ x IN ring_carrier(poly_ring k vs)
                      ==> a (poly_var k i) x = op i x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_ENDO_RING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(((V->num)->K)->((V->num)->K))ring`
    (CONJUNCTS_THEN2 (LABEL_TAC "lin") MP_TAC)) THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sc") (LABEL_TAC "gen")) THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,R)
      (\c:K. \x:(V->num)->K. if x IN ring_carrier(poly_ring k vs)
                             then poly_mul k (poly_const k c) x else poly_0 k)`
  (LABEL_TAC "hom") THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[ABC_POLAR_SMUL_ONE; ABC_POLAR_SMUL_ADD; ABC_POLAR_POLY_CLOSED; ABC_POLAR_SMUL_MUL;
    ABC_POLAR_SMUL_ZERO];
    ALL_TAC] THEN
  ABBREV_TAC
   `sm = \c:K. \x:(V->num)->K. if x IN ring_carrier(poly_ring k vs)
                               then poly_mul k (poly_const k c) x else poly_0 k`
  THEN
  ABBREV_TAC
   `gn = \i:V. if i IN vs
               then (\x:(V->num)->K. if x IN ring_carrier(poly_ring k vs)
                                     then (op:V->((V->num)->K)->((V->num)->K)) i x
                                     else poly_0 k)
               else ring_0 (R:(((V->num)->K)->((V->num)->K))ring)` THEN
  SUBGOAL_THEN
   `!i:V. i IN vs ==> (gn:V->((V->num)->K)->((V->num)->K)) i IN ring_carrier R`
  (LABEL_TAC "ein") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `R:(((V->num)->K)->((V->num)->K))ring`; `vs:V->bool`;
                 `sm:K->((V->num)->K)->((V->num)->K)`;
                 `gn:V->((V->num)->K)->((V->num)->K)`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pe")] THEN
  EXISTS_TAC
   `\u:(V->num)->K. poly_extend (k,R) (sm:K->((V->num)->K)->((V->num)->K))
                      (gn:V->((V->num)->K)->((V->num)->K)) u` THEN
  REWRITE_TAC[abc_polar_action] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_EXTEND];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST] THEN EXPAND_TAC "sm" THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `poly_add k (u:(V->num)->K) v = ring_add (poly_ring k vs) u v`
  SUBST1_TAC THENL [REWRITE_TAC[ABC_POLAR_POLY_RING_ADD]; ALL_TAC] THEN
  USE_THEN "pe" (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_ADD)) THEN
  DISCH_THEN(MP_TAC o SPECL [`u:(V->num)->K`; `v:(V->num)->K`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `poly_mul k (u:(V->num)->K) v = ring_mul (poly_ring k vs) u v`
  SUBST1_TAC THENL [REWRITE_TAC[ABC_POLAR_POLY_RING_MUL]; ALL_TAC] THEN
  USE_THEN "pe" (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_MUL)) THEN
  DISCH_THEN(MP_TAC o SPECL [`u:(V->num)->K`; `v:(V->num)->K`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[POLY_EXTEND_VAR]]);;

let ABC_POLAR_ACTION_C_APPLY = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) a c x.
        abc_polar_action k vs ws a /\ c IN ring_carrier k /\
        x IN ring_carrier(poly_ring k ws)
        ==> a (poly_const k c) x = poly_mul k (poly_const k c) x`,
  SIMP_TAC[abc_polar_action]);;

(* ------------------------------------------------------------------------- *)
(* The pairing by constant terms.                                            *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_ACTION_IN = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) a u x.
        abc_polar_action k vs ws a /\
        u IN ring_carrier(poly_ring k vs) /\ x IN ring_carrier(poly_ring k ws)
        ==> a u x IN ring_carrier(poly_ring k ws)`,
  REWRITE_TAC[abc_polar_action; abc_polar_poly_linear] THEN MESON_TAC[]);;

let ABC_POLAR_ACTION_ADD = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) a u v x.
        abc_polar_action k vs ws a /\
        u IN ring_carrier(poly_ring k vs) /\ v IN ring_carrier(poly_ring k vs) /\
        x IN ring_carrier(poly_ring k ws)
        ==> a (poly_add k u v) x = poly_add k (a u x) (a v x)`,
  SIMP_TAC[abc_polar_action]);;

let ABC_POLAR_ACTION_MUL = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) a u v x.
        abc_polar_action k vs ws a /\
        u IN ring_carrier(poly_ring k vs) /\ v IN ring_carrier(poly_ring k vs) /\
        x IN ring_carrier(poly_ring k ws)
        ==> a (poly_mul k u v) x = a u (a v x)`,
  SIMP_TAC[abc_polar_action]);;

let ABC_POLAR_ACTION_LINEAR = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) a u.
        abc_polar_action k vs ws a /\ u IN ring_carrier(poly_ring k vs)
        ==> abc_polar_poly_linear k ws ws (a u)`,
  SIMP_TAC[abc_polar_action]);;

let ABC_POLAR_ACTION_ONE = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) a x.
        abc_polar_action k vs ws a /\ x IN ring_carrier(poly_ring k ws)
        ==> a (poly_1 k) x = x /\ a (poly_const k (ring_1 k)) x = x`,
  ASM_SMT_TAC[poly_1; ABC_POLAR_ACTION_C_APPLY; RING_1; ABC_POLAR_POLY_RING_MUL;
    ABC_POLAR_POLY_RING_1; RING_MUL_LID]);;

let ABC_POLAR_ACTION_ZERO = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) a x.
        abc_polar_action k vs ws a /\ x IN ring_carrier(poly_ring k ws)
        ==> a (poly_0 k) x = poly_0 k`,
  ASM_SMT_TAC[poly_0; ABC_POLAR_ACTION_C_APPLY; RING_0; ABC_POLAR_POLY_RING_MUL;
    ABC_POLAR_POLY_RING_0; RING_MUL_LZERO]);;

let ABC_POLAR_ACTION_SUM = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) a (TS:I->bool) h x.
        abc_polar_action k vs ws a /\ FINITE TS /\
        (!i. i IN TS ==> h i IN ring_carrier(poly_ring k vs)) /\
        x IN ring_carrier(poly_ring k ws)
        ==> a (ring_sum (poly_ring k vs) TS h) x =
            ring_sum (poly_ring k ws) TS (\i. a (h i) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`TS:I->bool`,`TS:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [REWRITE_TAC[ABC_POLAR_POLY_RING_0] THEN ASM_MESON_TAC[ABC_POLAR_ACTION_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:I`; `TS:I->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_ACTION_IN; ABC_POLAR_POLY_RING_ADD] THEN
  ASM_SMT_TAC[ABC_POLAR_ACTION_ADD; RING_SUM]);;

let ABC_POLAR_SMUL_MONO_IN = prove
 (`!(k:K ring) (vs:V->bool) c m.
        c IN ring_carrier k /\ monomial vs m
        ==> poly_mul k (poly_const k c) (tr_mv_polynomial_monomial k m (ring_1 k))
            IN ring_carrier(poly_ring k vs)`,
  SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_MONO_IN]);;

let ABC_POLAR_SUPPORT_FACTS = prove
 (`!(k:K ring) (vs:V->bool) u.
        u IN ring_carrier(poly_ring k vs)
        ==> FINITE {m | ~(u m = ring_0 k)} /\
            (!m. m IN {m | ~(u m = ring_0 k)} ==> monomial vs m) /\
            (!m. u m IN ring_carrier k) /\
            ring_sum (poly_ring k vs) {m | ~(u m = ring_0 k)}
              (\m. poly_mul k (poly_const k (u m))
                     (tr_mv_polynomial_monomial k m (ring_1 k))) = u`,
  ASM_SMT_TAC[ABC_POLAR_POLY_SUPPORT; POLY_MONOMIAL_IN_CARRIER; ABC_POLAR_POLY_EXPAND]);;

let abc_polar_action_pair = new_definition
 `abc_polar_action_pair (a:((V->num)->K)->((W->num)->K)->((W->num)->K)) u x =
        a u x monomial_1`;;

let ABC_POLAR_ACTION_PAIR_MUL = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) a u v x.
        abc_polar_action k vs ws a /\
        u IN ring_carrier(poly_ring k vs) /\
        v IN ring_carrier(poly_ring k vs) /\
        x IN ring_carrier(poly_ring k ws)
        ==> abc_polar_action_pair a (poly_mul k u v) x =
            abc_polar_action_pair a u (a v x)`,
  SIMP_TAC[abc_polar_action_pair; ABC_POLAR_ACTION_MUL]);;

let ABC_POLAR_ACTION_PAIR_ONE = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) a x.
        abc_polar_action k vs ws a /\ x IN ring_carrier(poly_ring k ws)
        ==> abc_polar_action_pair a (poly_1 k) x = x monomial_1`,
  SIMP_TAC[abc_polar_action_pair; ABC_POLAR_ACTION_ONE]);;

(* ------------------------------------------------------------------------- *)
(* Lowering operators.                                                       *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_ACTION_PAIR_BILINEAR = prove
 (`!(k:K ring) (vs:V->bool) a.
        abc_polar_action k vs vs a
        ==> abc_polar_poly_bilinear k vs (abc_polar_action_pair a)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_polar_poly_bilinear; abc_polar_poly_functional;
              abc_polar_action_pair] THEN
  CONJ_TAC THEN X_GEN_TAC `y:(V->num)->K` THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER; ABC_POLAR_ACTION_IN];
    ASM_SMT_TAC[ABC_POLAR_ACTION_LINEAR; abc_polar_poly_linear; TR_MV_POLYNOMIAL_COEFF_ADD_APPLY];
    ASM_SMT_TAC[ABC_POLAR_ACTION_LINEAR; abc_polar_poly_linear; TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY];
    ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER; ABC_POLAR_ACTION_IN];
    MAP_EVERY X_GEN_TAC [`x:(V->num)->K`; `z:(V->num)->K`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ABC_POLAR_ACTION_ADD; TR_MV_POLYNOMIAL_COEFF_ADD_APPLY];
    MAP_EVERY X_GEN_TAC [`c:K`; `x:(V->num)->K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:((V->num)->K)->((V->num)->K)->((V->num)->K)) x y IN
                  ring_carrier(poly_ring k vs)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABC_POLAR_ACTION_IN]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABC_POLAR_ACTION_MUL; ABC_POLAR_POLY_CLOSED; ABC_POLAR_ACTION_C_APPLY;
      TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY]]);;

let abc_polar_action_lowers = new_definition
 `abc_polar_action_lowers (k:K ring) (vs:V->bool)
     (a:((V->num)->K)->((V->num)->K)->((V->num)->K)) (w:V->real) <=>
        !i g d. i IN vs /\ g IN ring_carrier(poly_ring k vs) /\
                abc_witt_homog k w d g
                ==> abc_witt_homog k w (d - w i) (a (poly_var k i) g)`;;

let ABC_POLAR_ACTION_LOWERS_MONO = prove
 (`!(k:K ring) (vs:V->bool) a w (m:V->num) g d.
        abc_polar_action k vs vs a /\ abc_polar_action_lowers k vs a w /\
        FINITE(monomial_vars m) /\ monomial_vars m SUBSET vs /\
        g IN ring_carrier(poly_ring k vs) /\ abc_witt_homog k w d g
        ==> abc_witt_homog k w (d - abc_witt_weight w m)
              (a (tr_mv_polynomial_monomial k m (ring_1 k)) g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. FINITE(monomial_vars m) /\ monomial_vars m SUBSET vs
        ==> !(g:(V->num)->K) d.
               g IN ring_carrier(poly_ring (k:K ring) vs) /\
               abc_witt_homog k (w:V->real) d g
               ==> abc_witt_homog k w (d - abc_witt_weight w m)
                     ((a:((V->num)->K)->((V->num)->K)->((V->num)->K))
                        (tr_mv_polynomial_monomial k m (ring_1 k)) g)`
  (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC ABC_HOMOGENEOUS_MONOMIAL_INDUCT THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_mv_polynomial_monomial; poly_const; ABC_POLAR_ACTION_ONE;
     ABC_WITT_WEIGHT_MONOMIAL_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:V->num`; `i:V`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`h:(V->num)->K`; `e:real`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_WITT_WEIGHT_MONOMIAL_MUL; MONOMIAL_VARS_VAR; FINITE_SING;
               ABC_WITT_WEIGHT_MONOMIAL_VAR] THEN
  MP_TAC(ISPECL [`k:K ring`; `monomial_mul (n:V->num) (monomial_var i)`;
                 `ring_1 (k:K ring)`; `i:V`]
                ABC_HOMOGENEOUS_MONOMIAL_MUL_VAR) THEN
  SUBGOAL_THEN
   `monomial_div (monomial_mul (n:V->num) (monomial_var i)) (monomial_var i) =
    n`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; monomial_div; monomial_mul; ADD_SUB]; ALL_TAC] THEN
  ASM_SMT_TAC[MONOMIAL_VARS_MUL; FINITE_UNION; MONOMIAL_VARS_VAR; FINITE_SING; RING_1; monomial_mul;
    monomial_var; TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; ABC_POLAR_POLY_CLOSED;
    ABC_POLAR_ACTION_MUL; ABC_POLAR_ACTION_IN; abc_polar_action_lowers]);;

let ABC_POLAR_ACTION_LOWERS_HOMOG = prove
 (`!(k:K ring) (vs:V->bool) a w u g e d.
        abc_polar_action k vs vs a /\ abc_polar_action_lowers k vs a w /\
        u IN ring_carrier(poly_ring k vs) /\ abc_witt_homog k w e u /\
        g IN ring_carrier(poly_ring k vs) /\ abc_witt_homog k w d g
        ==> abc_witt_homog k w (d - e) (a u g)`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP ABC_POLAR_SUPPORT_FACTS (ASSUME
    `(u:(V->num)->K) IN ring_carrier(poly_ring k vs)`)) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV)
    [SYM th]) THEN
  ASM_SIMP_TAC[ABC_POLAR_ACTION_SUM; ABC_POLAR_SMUL_MONO_IN] THEN
  MATCH_MP_TAC ABC_WITT_HOMOG_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `tr_mv_polynomial_monomial (k:K ring) (m:V->num) (ring_1 k) IN
                ring_carrier(poly_ring k vs)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_MONO_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:((V->num)->K)->((V->num)->K)->((V->num)->K))
                  (tr_mv_polynomial_monomial k (m:V->num) (ring_1 k)) g IN
                ring_carrier(poly_ring k vs)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_ACTION_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_ACTION_MUL; ABC_POLAR_POLY_CLOSED] THEN
  ASM_SIMP_TAC[ABC_POLAR_ACTION_C_APPLY] THEN
  ASM_SMT_TAC[ABC_POLAR_POLY_CLOSED; ABC_WITT_HOMOG_C_MUL; POLY_RING_IMP_POLYNOMIAL;
    abc_witt_homog; abc_witt_on_supp; ABC_POLAR_ACTION_LOWERS_MONO;
    monomial]);;

let ABC_POLAR_ACTION_LOWERS_GRADED = prove
 (`!(k:K ring) (vs:V->bool) a w.
        abc_polar_action k vs vs a /\ abc_polar_action_lowers k vs a w
        ==> abc_polar_graded_pair k vs (abc_polar_action_pair a) w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_graded_pair; abc_polar_action_pair] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`;
    `a:((V->num)->K)->((V->num)->K)->((V->num)->K)`; `w:V->real`; `m:V->num`;
    `tr_mv_polynomial_monomial (k:K ring) (n:V->num) (ring_1 k)`;
    `abc_witt_weight (w:V->real) n`] ABC_POLAR_ACTION_LOWERS_MONO) THEN
  ASM_SMT_TAC[ABC_POLAR_MONO_IN; ABC_WITT_HOMOG_MONOMIAL; monomial; abc_witt_homog;
    abc_witt_on_supp; ABC_WITT_WEIGHT_MONOMIAL_1]);;

let ABC_POLAR_ACTION_LOWERS_DEG = prove
 (`!(k:K ring) (vs:V->bool) a w u g e d.
        abc_polar_action k vs vs a /\ abc_polar_action_lowers k vs a w /\
        u IN ring_carrier(poly_ring k vs) /\ abc_witt_low k w e u /\
        g IN ring_carrier(poly_ring k vs) /\ abc_witt_deg k w d g
        ==> abc_witt_deg k w (d - e) (a u g)`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP ABC_POLAR_SUPPORT_FACTS (ASSUME
    `(u:(V->num)->K) IN ring_carrier(poly_ring k vs)`)) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV)
    [SYM th]) THEN
  ASM_SIMP_TAC[ABC_POLAR_ACTION_SUM; ABC_POLAR_SMUL_MONO_IN] THEN
  MATCH_MP_TAC ABC_WITT_DEG_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `poly_mul k (poly_const k ((u:(V->num)->K) m))
                  (tr_mv_polynomial_monomial k m (ring_1 k)) IN
                ring_carrier(poly_ring k vs)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_SMUL_MONO_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_ACTION_IN] THEN
  STRIP_ASSUME_TAC(MATCH_MP ABC_POLAR_SUPPORT_FACTS (ASSUME
    `(g:(V->num)->K) IN ring_carrier(poly_ring k vs)`)) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `vs:V->bool`;
    `(a:((V->num)->K)->((V->num)->K)->((V->num)->K))
       (poly_mul k (poly_const k ((u:(V->num)->K) m))
                  (tr_mv_polynomial_monomial k m (ring_1 k)))`;
    `\n. poly_mul (k:K ring) (poly_const k ((g:(V->num)->K) n))
                  (tr_mv_polynomial_monomial k n (ring_1 k))`;
    `{n | ~((g:(V->num)->K) n = ring_0 k)}`] ABC_POLAR_POLY_LINEAR_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_SMUL_MONO_IN; ABC_POLAR_ACTION_LINEAR];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ABC_WITT_DEG_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:V->num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_ACTION_IN; ABC_POLAR_SMUL_MONO_IN] THEN
  MATCH_MP_TAC ABC_WITT_DEG_MONO THEN
  EXISTS_TAC `abc_witt_weight (w:V->real) n - abc_witt_weight w m` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_WITT_HOMOG_DEG THEN
    MATCH_MP_TAC ABC_POLAR_ACTION_LOWERS_HOMOG THEN
    ASM_SMT_TAC[ABC_POLAR_SMUL_MONO_IN; ABC_WITT_HOMOG_C_MUL; ABC_WITT_HOMOG_MONOMIAL;
      POLY_RING_IMP_POLYNOMIAL; ABC_POLAR_MONO_IN];
    ALL_TAC] THEN
  ASM_SMT_TAC[abc_witt_deg; abc_witt_on_supp; abc_witt_low]);;

let ABC_POLAR_LOW_ZERO_OF_NONNEG = prove
 (`!(k:K ring) (vs:V->bool) w u.
        (!i. i IN vs ==> &0 <= w i) /\ u IN ring_carrier(poly_ring k vs)
        ==> abc_witt_low k w (&0) u`,
  ASM_SMT_TAC[abc_witt_low; abc_witt_on_supp; ABC_POLAR_POLY_SUPPORT_MONOMIAL; monomial;
    abc_witt_weight; SUM_POS_LE; REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Induction on real bounds and the perfect pairing criterion.               *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_WEIGHT_INDUCTION = prove
 (`!(P:real->bool) d.
        (!e. e < &0 ==> P e) /\
        (!e. &0 <= e /\ (!t. t <= e - &1 ==> P t) ==> P e)
        ==> P d`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "step")) THEN
  SUBGOAL_THEN `!n d. d < &n ==> (P:real->bool) d` MP_TAC THENL
   [INDUCT_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `d:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  DISCH_THEN(MP_TAC o SPECL [`n + 1`; `d:real`]) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC; REWRITE_TAC[]]);;

let ABC_POLAR_WEIGHT_INDUCTION_ALL = prove
 (`!(P:real->bool).
        (!e. e < &0 ==> P e) /\
        (!e. &0 <= e /\ (!t. t <= e - &1 ==> P t) ==> P e)
        ==> !d. P d`,
  SMT_TAC[ABC_POLAR_WEIGHT_INDUCTION]);;

let abc_polar_through = new_definition
 `abc_polar_through (k:K ring) (vs:V->bool) (w:V->real) (d:real) =
        abc_polar_restrict_support k vs {m | abc_witt_weight w m <= d}`;;

let ABC_POLAR_DEG_IN_THROUGH = prove
 (`!(k:K ring) (vs:V->bool) w d g.
        g IN ring_carrier(poly_ring k vs) /\ abc_witt_deg k w d g
        ==> g IN abc_polar_through k vs w d`,
  REWRITE_TAC[abc_polar_through; ABC_POLAR_IN_RESTRICT_SUPPORT; abc_witt_deg;
              abc_witt_on_supp; IN_ELIM_THM] THEN MESON_TAC[]);;

let ABC_POLAR_THROUGH_DEG = prove
 (`!(k:K ring) (vs:V->bool) w d g.
        g IN abc_polar_through k vs w d
        ==> g IN ring_carrier(poly_ring k vs) /\ abc_witt_deg k w d g`,
  REWRITE_TAC[abc_polar_through; ABC_POLAR_IN_RESTRICT_SUPPORT; abc_witt_deg;
              abc_witt_on_supp; IN_ELIM_THM] THEN MESON_TAC[]);;

let ABC_POLAR_MONO_IN_THROUGH = prove
 (`!(k:K ring) (vs:V->bool) w d m.
        monomial vs m /\ abc_witt_weight w m <= d
        ==> tr_mv_polynomial_monomial k m (ring_1 k) IN abc_polar_through k vs w d`,
  ASM_SMT_TAC[ABC_POLAR_DEG_IN_THROUGH; ABC_POLAR_MONO_IN; ABC_WITT_DEG_MONOMIAL]);;

let ABC_POLAR_THROUGH_FINITE = prove
 (`!(k:K ring) (vs:V->bool) w d.
        FINITE vs /\ (!i. i IN vs ==> &0 < w i)
        ==> abc_polar_through k vs w d =
            abc_polar_restrict_support k vs
              {m | monomial_vars m SUBSET vs /\ abc_witt_weight w m <= d} /\
            FINITE {m | monomial_vars m SUBSET vs /\ abc_witt_weight w m <= d}`,
  REPEAT STRIP_TAC THENL
   [ALL_TAC; MATCH_MP_TAC ABC_WITT_FINITE_WEIGHT_LE THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[abc_polar_through; EXTENSION; ABC_POLAR_IN_RESTRICT_SUPPORT;
              IN_ELIM_THM] THEN
  ASM_SMT_TAC[ABC_POLAR_POLY_SUPPORT_MONOMIAL; monomial]);;

let ABC_POLAR_ACTION_LOWERS_PERFECT = prove
 (`!(k:K ring) (vs:V->bool) a w d.
        field k /\ FINITE vs /\
        abc_polar_action k vs vs a /\ abc_polar_action_lowers k vs a w /\
        (!i. i IN vs ==> &1 <= w i) /\
        (!g. g IN ring_carrier(poly_ring k vs) /\ abc_witt_deg k w d g /\
             g monomial_1 = ring_0 k /\
             (!i. i IN vs ==> a (poly_var k i) g = poly_0 k)
             ==> g = poly_0 k)
        ==> abc_polar_perfect_on k vs (abc_polar_action_pair a)
                                 (abc_polar_through k vs w d)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "kernel") THEN
  SUBGOAL_THEN `!i. i IN vs ==> &0 < (w:V->real) i` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e <= d
        ==> !g:(V->num)->K.
                g IN ring_carrier(poly_ring (k:K ring) (vs:V->bool)) /\
                abc_witt_deg k (w:V->real) e g /\
                (!u:(V->num)->K. u IN ring_carrier(poly_ring k vs) /\
                     abc_witt_deg k w e u
                     ==> abc_polar_action_pair
                           (a:((V->num)->K)->((V->num)->K)->((V->num)->K)) u g =
                         ring_0 k)
                ==> g = poly_0 k`
  (LABEL_TAC "claim") THENL
   [MATCH_MP_TAC ABC_POLAR_WEIGHT_INDUCTION_ALL THEN CONJ_TAC THENL
     [X_GEN_TAC `e:real` THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; poly_0; poly_const; COND_ID] THEN
      ASM_SMT_TAC[ABC_POLAR_LOW_ZERO_OF_NONNEG; abc_witt_low; abc_witt_on_supp; abc_witt_deg];
      ALL_TAC] THEN
    X_GEN_TAC `e:real` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih")) THEN
    DISCH_TAC THEN X_GEN_TAC `g:(V->num)->K` THEN STRIP_TAC THEN
    REMOVE_THEN "kernel" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[ABC_WITT_DEG_MONO];
      ASM_SMT_TAC[ABC_POLAR_ACTION_PAIR_ONE; ABC_POLAR_POLY_CLOSED; ABC_WITT_DEG_ONE];
      ALL_TAC] THEN
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `e - (w:V->real) i`) THEN
    SUBGOAL_THEN `poly_var (k:K ring) (i:V) IN ring_carrier(poly_ring k vs)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= (w:V->real) i` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `&1 <= (w:V->real) i` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[ABC_POLAR_ACTION_IN] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[ABC_POLAR_ACTION_LOWERS_DEG; ABC_WITT_LOW_X; REAL_LE_REFL];
      ALL_TAC] THEN
    X_GEN_TAC `u:(V->num)->K` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM ABC_POLAR_ACTION_PAIR_MUL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED] THEN
    SUBGOAL_THEN `e = (e - (w:V->real) i) + w i` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[ABC_WITT_DEG_MUL; ABC_WITT_DEG_X; POLY_RING_IMP_POLYNOMIAL];
    ALL_TAC] THEN
  REMOVE_THEN "kernel" (K ALL_TAC) THEN
  MP_TAC(SPEC_ALL ABC_POLAR_THROUGH_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC ABC_POLAR_PERFECT_ON_OF_RIGHT THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_ACTION_PAIR_BILINEAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:(V->num)->K` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "kill")) THEN
  REWRITE_TAC[ABC_POLAR_IN_RESTRICT_SUPPORT; IN_ELIM_THM] THEN STRIP_TAC THEN
  REMOVE_THEN "claim" (MP_TAC o SPEC `d:real`) THEN ASM_SMT_TAC[abc_witt_deg;
    abc_witt_on_supp; ABC_POLAR_IN_RESTRICT_SUPPORT; ABC_POLAR_POLY_SUPPORT_MONOMIAL; monomial]);;

(* ------------------------------------------------------------------------- *)
(* Intertwining.                                                             *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_INTERTWINE = prove
 (`!(k:K ring) (vs:V->bool) (ws1:W->bool) (ws2:X->bool) a b f u v.
        abc_polar_action k vs ws1 a /\ abc_polar_action k vs ws2 b /\
        abc_polar_poly_linear k ws1 ws2 f /\
        (!i x. i IN vs /\ x IN ring_carrier(poly_ring k ws1)
               ==> f (a (poly_var k i) x) = b (poly_var k i) (f x)) /\
        u IN ring_carrier(poly_ring k vs) /\
        v IN ring_carrier(poly_ring k ws1)
        ==> f (a u v) = b u (f v)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`v:(W->num)->K`,`v:(W->num)->K`) THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  SPEC_TAC(`u:(V->num)->K`,`u:(V->num)->K`) THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN
  REWRITE_TAC[ABC_POLAR_POLY_RING_ADD; ABC_POLAR_POLY_RING_MUL] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_polar_poly_linear]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_ACTION_C_APPLY];
    ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `v:(W->num)->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:((W->num)->K)->((X->num)->K)) v IN ring_carrier(poly_ring k (ws2:X->bool))` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABC_POLAR_ACTION_ADD; ABC_POLAR_ACTION_IN];
    ASM_SMT_TAC[ABC_POLAR_ACTION_MUL; ABC_POLAR_ACTION_IN]]);;

let ABC_POLAR_ACTION_COMMUTES_WITH = prove
 (`!(k:K ring) (vs:V->bool) a f u x.
        abc_polar_action k vs vs a /\ abc_polar_poly_linear k vs vs f /\
        (!i y. i IN vs /\ y IN ring_carrier(poly_ring k vs)
               ==> f (a (poly_var k i) y) = a (poly_var k i) (f y)) /\
        u IN ring_carrier(poly_ring k vs) /\
        x IN ring_carrier(poly_ring k vs)
        ==> f (a u x) = a u (f x)`,
  ASM_SMT_TAC[ABC_POLAR_INTERTWINE]);;

(* ------------------------------------------------------------------------- *)
(* Further graded pairing lemmas.                                            *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_GRADED_PAIR_APPLY_RESPONSE_ALL = prove
 (`!(k:K ring) (vs:V->bool) b w d l y.
        field k /\ abc_polar_poly_bilinear k vs b /\
        abc_polar_graded_pair k vs b w /\
        abc_polar_perfect_on k vs b (abc_polar_through k vs w d) /\
        abc_polar_poly_functional k vs l /\
        (!m. monomial vs m /\ d < abc_witt_weight w m
             ==> l (tr_mv_polynomial_monomial k m (ring_1 k)) = ring_0 k) /\
        y IN ring_carrier(poly_ring k vs)
        ==> b y (abc_polar_perfect_on_response b
                   (abc_polar_through k vs w d) l) =
            l y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `b:((V->num)->K)->((V->num)->K)->K`;
                 `abc_polar_through (k:K ring) (vs:V->bool) w d`;
                 `l:((V->num)->K)->K`] ABC_POLAR_PERFECT_ON_RESPONSE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `r = abc_polar_perfect_on_response (b:((V->num)->K)->((V->num)->K)->K)
                    (abc_polar_through k (vs:V->bool) w d) l` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_POLAR_THROUGH_DEG) THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `\y:(V->num)->K. b y (r:(V->num)->K):K`;
                 `y:(V->num)->K`] ABC_POLAR_FUNCTIONAL_EXPAND) THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `l:((V->num)->K)->K`;
                 `y:(V->num)->K`] ABC_POLAR_FUNCTIONAL_EXPAND) THEN
  ASM_SIMP_TAC[ABC_POLAR_BILINEAR_RIGHT] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `monomial (vs:V->bool) m` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_POLY_SUPPORT_MONOMIAL]; ALL_TAC] THEN
  ASM_CASES_TAC `abc_witt_weight (w:V->real) m <= d` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[ABC_POLAR_MONO_IN_THROUGH];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th
   (CONJ (ASSUME `monomial (vs:V->bool) m`)
         (REWRITE_RULE[REAL_NOT_LE] (ASSUME `~(abc_witt_weight (w:V->real) m <= d)`)))]) THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`;
                 `(b:((V->num)->K)->((V->num)->K)->K)
                    (tr_mv_polynomial_monomial k (m:V->num) (ring_1 k))`;
                 `r:(V->num)->K`] ABC_POLAR_FUNCTIONAL_EXPAND) THEN
  ASM_SIMP_TAC[ABC_POLAR_BILINEAR_LEFT; ABC_POLAR_MONO_IN] THEN ASM_SMT_TAC[RING_SUM_EQ_0;
    ABC_POLAR_POLY_SUPPORT_MONOMIAL; abc_polar_graded_pair; abc_witt_deg; abc_witt_on_supp;
    RING_MUL_RZERO; POLY_MONOMIAL_IN_CARRIER]);;

let ABC_POLAR_PERFECT_ON_EXT_MONOMIAL = prove
 (`!(k:K ring) (vs:V->bool) b w d g f.
        field k /\ abc_polar_poly_bilinear k vs b /\
        abc_polar_perfect_on k vs b (abc_polar_through k vs w d) /\
        g IN ring_carrier(poly_ring k vs) /\ abc_witt_deg k w d g /\
        f IN ring_carrier(poly_ring k vs) /\ abc_witt_deg k w d f /\
        (!m. monomial vs m /\ abc_witt_weight w m <= d
             ==> b (tr_mv_polynomial_monomial k m (ring_1 k)) g =
                 b (tr_mv_polynomial_monomial k m (ring_1 k)) f)
        ==> g = f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_POLAR_PERFECT_ON_EXT_RIGHT THEN MAP_EVERY EXISTS_TAC [`k:K ring`; `vs:V->bool`;
    `b:((V->num)->K)->((V->num)->K)->K`; `abc_polar_through (k:K ring) (vs:V->bool) w d`] THEN
  ASM_SIMP_TAC[ABC_POLAR_DEG_IN_THROUGH] THEN
  X_GEN_TAC `y:(V->num)->K` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_POLAR_THROUGH_DEG) THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `\y:(V->num)->K. b y (g:(V->num)->K):K`;
                 `y:(V->num)->K`] ABC_POLAR_FUNCTIONAL_EXPAND) THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `\y:(V->num)->K. b y (f:(V->num)->K):K`;
                 `y:(V->num)->K`] ABC_POLAR_FUNCTIONAL_EXPAND) THEN
  ASM_SIMP_TAC[ABC_POLAR_BILINEAR_RIGHT] THEN
  ASM_SMT_TAC[RING_SUM_EQ; ABC_POLAR_POLY_SUPPORT_MONOMIAL; abc_witt_deg;
    abc_witt_on_supp]);;

let ABC_POLAR_GRADED_PAIR_ZERO_OF_DEG_LT = prove
 (`!(k:K ring) (vs:V->bool) b w d e u f.
        abc_polar_poly_bilinear k vs b /\ abc_polar_graded_pair k vs b w /\
        u IN ring_carrier(poly_ring k vs) /\ abc_witt_homog k w e u /\
        f IN ring_carrier(poly_ring k vs) /\ abc_witt_deg k w d f /\ d < e
        ==> b u f = ring_0 k`,
  ASM_SMT_TAC[ABC_POLAR_GRADED_PAIR_DETECT_OVERLAP; abc_witt_homog; abc_witt_deg;
    abc_witt_on_supp]);;
