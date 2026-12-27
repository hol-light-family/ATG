(* ========================================================================= *)
(* Witt packing: truncated Witt vectors, the coefficientwise map, the        *)
(* truncated Teichmuller map, and the Witt grids that encode n-tuples of     *)
(* residues mod q^e as single truncated Witt vectors over a field of         *)
(* characteristic q.                                                         *)
(*                                                                           *)
(* Truncated Witt vectors. For a ring r:A ring,                              *)
(*   rh_marginal_witt_packing_witt q e r : (num->A) ring                     *)
(* has carrier the functions x:num->A with x i in the carrier of r for i < e *)
(* and ARB for i >= e (cartesian_product); addition and multiplication are   *)
(* given below e by the Witt polynomials witt_add_poly q i and witt_mul_poly *)
(* q i of FLT/wittvectors.ml and FLT/wittring.ml (defined for all            *)
(* primes q); zero and one are (0,0,...) and (1,0,...); the negation is the  *)
(* additive inverse (chosen; FLT/wittring.ml uses coordinatewise             *)
(* negation, valid only for odd primes). RH_MARGINAL_WITT_PACKING_WITT: for  *)
(* a prime q this is a ring with these operations. The coefficients of x     *)
(* are the x i with i < e.                                                   *)
(*                                                                           *)
(* The map along f is rh_marginal_witt_packing_map e f (coefficientwise;     *)
(* RH_MARGINAL_WITT_PACKING_COEFF_MAP is for i < e), a ring homomorphism     *)
(* for ring homomorphisms f (RH_MARGINAL_WITT_PACKING_MAP_HOM). The          *)
(* truncated Teichmuller map is rh_marginal_witt_packing_teich q e r, with   *)
(* values the vectors (x,0,0,...) (RH_MARGINAL_WITT_PACKING_TEICH); its      *)
(* argument q is not used.                                                   *)
(*                                                                           *)
(* Grids. A grid is given by the predicate                                   *)
(* rh_marginal_witt_packing_grid q e n k grid enc for a field k:A ring, a    *)
(* set grid of elements of k and enc:(num->int)->(num->A); its first         *)
(* conjuncts are prime q and field k, then the conditions on grid and enc.   *)
(* The n-tuples of residues mod q^e with their additive group are            *)
(* product_group of the indices i < n and                                    *)
(* ring_additive_group (integer_mod_ring (q EXP e)); that enc is additive    *)
(* is group_homomorphism into the additive group of the truncated Witt       *)
(* vectors over k; the conditions that enc is injective and has its          *)
(* coefficients in the grid are on the carrier of that product group.        *)
(* Grids exist (RH_MARGINAL_WITT_PACKING_GRID_NONEMPTY) for n nonzero when   *)
(* algebraically_closed_field k and ring_char k = q.                         *)
(*                                                                           *)
(* Helpers. rh_marginal_witt_packing_negone q r is the Witt vector -1        *)
(* ((-1,-1,...) for q = 2, (-1,0,0,...) otherwise) and                       *)
(* rh_marginal_witt_packing_full q r is the ring of all Witt vectors for     *)
(* every prime q, with negation x |-> (-1) x (witt_ring of                   *)
(* FLT/wittring.ml needs q odd); its ring axioms are proved as in            *)
(* FLT/wittring.ml (ghost components over Z[A], then transport). The         *)
(* truncated ring is its image under restriction to the indices i < e        *)
(* (RH_MARGINAL_WITT_PACKING_TRUNC_HOM). For                                 *)
(* RH_MARGINAL_WITT_PACKING_GRID_NONEMPTY: the grid is the subfield of k of  *)
(* the q^n roots of x^(q^n) = x                                              *)
(* (ALGEBRAICALLY_CLOSED_FIELD_FINITE_SUBFIELD), enc c is the sum of the c_j *)
(* [b_j] for a basis b_j of the grid over the prime field, q x = V(F x) in   *)
(* characteristic q (RH_MARGINAL_WITT_PACKING_FULL_P_MUL) gives q^e = 0 and  *)
(* injectivity, and surjectivity onto the vectors with coordinates in the    *)
(* grid is by counting.                                                      *)
(*                                                                           *)
(* Priority: prioritize_num; ring elements are typed.                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/fieldtheory.ml";;
needs "FLT/wittring.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Truncated Witt vectors.                                                   *)
(* ------------------------------------------------------------------------- *)

let rh_marginal_witt_packing_witt_carrier = new_definition
 `rh_marginal_witt_packing_witt_carrier (e:num) (r:A ring) =
        cartesian_product {i | i < e} (\i. ring_carrier r)`;;

let rh_marginal_witt_packing_witt_zero = new_definition
 `rh_marginal_witt_packing_witt_zero (e:num) (r:A ring) =
        RESTRICTION {i | i < e} (\i. ring_0 r)`;;

let rh_marginal_witt_packing_witt_one = new_definition
 `rh_marginal_witt_packing_witt_one (e:num) (r:A ring) =
        RESTRICTION {i | i < e} (\i. if i = 0 then ring_1 r else ring_0 r)`;;

let rh_marginal_witt_packing_witt_add = new_definition
 `rh_marginal_witt_packing_witt_add (q:num) (e:num) (r:A ring) x y =
        RESTRICTION {i | i < e}
          (\i. poly_extend (integer_ring,r) (ring_of_int r)
                 (\v. if FST v then x(SND v) else y(SND v))
                 (witt_add_poly q i))`;;

let rh_marginal_witt_packing_witt_mul = new_definition
 `rh_marginal_witt_packing_witt_mul (q:num) (e:num) (r:A ring) x y =
        RESTRICTION {i | i < e}
          (\i. poly_extend (integer_ring,r) (ring_of_int r)
                 (\v. if FST v then x(SND v) else y(SND v))
                 (witt_mul_poly q i))`;;

let rh_marginal_witt_packing_witt_neg = new_definition
 `rh_marginal_witt_packing_witt_neg (q:num) (e:num) (r:A ring) (x:num->A) =
        @y. y IN rh_marginal_witt_packing_witt_carrier e r /\
            rh_marginal_witt_packing_witt_add q e r x y =
            rh_marginal_witt_packing_witt_zero e r`;;

let rh_marginal_witt_packing_witt = new_definition
 `rh_marginal_witt_packing_witt (q:num) (e:num) (r:A ring) =
        ring(rh_marginal_witt_packing_witt_carrier e r,
             rh_marginal_witt_packing_witt_zero e r,
             rh_marginal_witt_packing_witt_one e r,
             rh_marginal_witt_packing_witt_neg q e r,
             rh_marginal_witt_packing_witt_add q e r,
             rh_marginal_witt_packing_witt_mul q e r)`;;

let rh_marginal_witt_packing_negone = new_definition
 `rh_marginal_witt_packing_negone (q:num) (r:A ring) (i:num) =
        if q = 2 \/ i = 0 then ring_neg r (ring_1 r) else ring_0 r`;;

let rh_marginal_witt_packing_full = new_definition
 `rh_marginal_witt_packing_full (q:num) (r:A ring) =
    ring({x:num->A | !i. x i IN ring_carrier r},
         (\i. ring_0 r),
         (\i. if i = 0 then ring_1 r else ring_0 r),
         (\x i. poly_extend (integer_ring,r) (ring_of_int r)
                  (\v. if FST v then rh_marginal_witt_packing_negone q r (SND v)
                       else x(SND v))
                  (witt_mul_poly q i)),
         (\x y i. poly_extend (integer_ring,r) (ring_of_int r)
                    (\v. if FST v then x(SND v) else y(SND v))
                    (witt_add_poly q i)),
         (\x y i. poly_extend (integer_ring,r) (ring_of_int r)
                    (\v. if FST v then x(SND v) else y(SND v))
                    (witt_mul_poly q i)))`;;

let RH_MARGINAL_WITT_PACKING_NEGONE_IN = prove
 (`!q (r:A ring) i. rh_marginal_witt_packing_negone q r i IN ring_carrier r`,
  ASM_SMT_TAC[rh_marginal_witt_packing_negone; RING_NEG; RING_1; RING_0]);;

let RH_MARGINAL_WITT_PACKING_TWO_POW_SUM = prove
 (`!(r:A ring) k.
        ring_add r (ring_sum r {i | i <= k} (\i. ring_of_num r (2 EXP i)))
                   (ring_1 r) =
        ring_of_num r (2 EXP SUC k)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ARITH_RULE `i <= 0 <=> i = 0`; SING_GSPEC; RING_SUM_SING;
                RING_OF_NUM] THEN
    ASM_SMT_TAC[RING_OF_NUM_1; RING_OF_NUM_ADD];
    ALL_TAC] THEN
  SIMP_TAC[RING_SUM_CLAUSES_LE; RING_OF_NUM] THEN
  REWRITE_TAC[LT_SUC_LE] THEN
  ASM_SMT_TAC[RING_ADD_AC; RING_SUM; RING_OF_NUM; RING_1; RING_OF_NUM_ADD;
    EXP]);;

let RH_MARGINAL_WITT_PACKING_NEGONE_GHOST = prove
 (`!q (r:A ring) k.
        prime q
        ==> ring_sum r {i | i <= k}
              (\i. ring_mul r (ring_of_num r (q EXP i))
                     (ring_pow r (rh_marginal_witt_packing_negone q r i)
                                 (q EXP (k - i)))) =
            ring_neg r (ring_1 r)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `q = 2` THENL
   [ASM_REWRITE_TAC[rh_marginal_witt_packing_negone] THEN
    STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THENL
     [SIMP_TAC[ARITH_RULE `i <= 0 <=> i = 0`; SING_GSPEC; RING_SUM_SING;
               SUB_REFL; EXP; RING_POW_1; RING_OF_NUM_1; RING_MUL_LID;
               RING_NEG; RING_1];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `2`; `\i:num. ring_neg r (ring_1 r):A`;
                   `n:num`] WITT_GHOST_SUC)) THEN
    ANTS_TAC THENL [SIMP_TAC[RING_NEG; RING_1]; DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[RING_POW_NEG; RING_1; ARITH_EVEN; RING_POW_ONE; RING_MUL_RID;
      RING_OF_NUM; GSYM(SPEC `r:A ring` RH_MARGINAL_WITT_PACKING_TWO_POW_SUM)]
      THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`r:A ring`; lhand(lhand w)] (RING_RULE
     `!r s:A. s IN ring_carrier r
              ==> ring_add r s (ring_mul r (ring_add r s (ring_1 r))
                                           (ring_neg r (ring_1 r))) =
                  ring_neg r (ring_1 r)`))) THEN
    REWRITE_TAC[RING_SUM] THEN DISCH_THEN ACCEPT_TAC;
    ASM_SIMP_TAC[rh_marginal_witt_packing_negone; WITT_GHOST_TEICHMULLER;
      RING_NEG; RING_1; PRIME_IMP_NZ] THEN
    MP_TAC(SPEC `q:num` PRIME_ODD) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_POW_NEG; RING_1; RING_POW_ONE; GSYM NOT_ODD; ODD_EXP]]);;

let RH_MARGINAL_WITT_PACKING_NEGONE_HOM = prove
 (`!q (r:A ring) (s:B ring) f i.
        ring_homomorphism(r,s) f
        ==> f(rh_marginal_witt_packing_negone q r i) =
            rh_marginal_witt_packing_negone q s i`,
  ASM_SMT_TAC[rh_marginal_witt_packing_negone; RING_HOMOMORPHISM_NEG;
    RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_1]);;

let RH_MARGINAL_WITT_PACKING_PULLBACK = prove
 (`!(U:C ring) (s:D->bool) z w n a m (gh:num->D->C).
        z IN s /\ w IN s /\ (!x. x IN s ==> n x IN s) /\
        (!x y. x IN s /\ y IN s ==> a x y IN s) /\
        (!x y. x IN s /\ y IN s ==> m x y IN s) /\
        (!k x. x IN s ==> gh k x IN ring_carrier U) /\
        (!k. gh k z = ring_0 U) /\ (!k. gh k w = ring_1 U) /\
        (!k x. x IN s ==> gh k (n x) = ring_neg U (gh k x)) /\
        (!k x y. x IN s /\ y IN s
                 ==> gh k (a x y) = ring_add U (gh k x) (gh k y)) /\
        (!k x y. x IN s /\ y IN s
                 ==> gh k (m x y) = ring_mul U (gh k x) (gh k y)) /\
        (!x y. x IN s /\ y IN s /\ (!k. gh k x = gh k y) ==> x = y)
        ==> ring_operations(ring(s,z,w,n,a,m)) = (s,z,w,n,a,m)`,
  MATCH_ACCEPT_TAC WITT_RING_PULLBACK);;

let RH_MARGINAL_WITT_PACKING_PUSHFORWARD = prove
 (`!(r:C ring) (s:D->bool) z w n a m (e:C->D).
        IMAGE e (ring_carrier r) = s /\ e(ring_0 r) = z /\
        e(ring_1 r) = w /\
        (!x. x IN ring_carrier r ==> e(ring_neg r x) = n(e x)) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> e(ring_add r x y) = a (e x) (e y)) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> e(ring_mul r x y) = m (e x) (e y))
        ==> ring_operations(ring(s,z,w,n,a,m)) = (s,z,w,n,a,m)`,
  MATCH_ACCEPT_TAC WITT_RING_PUSHFORWARD);;

let RH_MARGINAL_WITT_PACKING_OPSPLIT = prove
 (`!(r:C ring) s z w n a m.
        ring_operations r = (s,z,w,n,a,m)
        ==> ring_carrier r = s /\ ring_0 r = z /\ ring_1 r = w /\
            ring_neg r = n /\ ring_add r = a /\ ring_mul r = m`,
  SIMP_TAC[ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul]);;

let RH_MARGINAL_WITT_PACKING_FULL_DOMAIN = prove
 (`!q (U:A ring).
        prime q /\ integral_domain U /\ ring_char U = 0
        ==> ring_operations(rh_marginal_witt_packing_full q U) =
            ({x | !i. x i IN ring_carrier U},
             (\i. ring_0 U),
             (\i. if i = 0 then ring_1 U else ring_0 U),
             (\x i. poly_extend (integer_ring,U) (ring_of_int U)
                      (\v. if FST v
                           then rh_marginal_witt_packing_negone q U (SND v)
                           else x(SND v))
                      (witt_mul_poly q i)),
             (\x y i. poly_extend (integer_ring,U) (ring_of_int U)
                        (\v. if FST v then x(SND v) else y(SND v))
                        (witt_add_poly q i)),
             (\x y i. poly_extend (integer_ring,U) (ring_of_int U)
                        (\v. if FST v then x(SND v) else y(SND v))
                        (witt_mul_poly q i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_marginal_witt_packing_full] THEN
  MATCH_MP_TAC(INST_TYPE [`:A`,`:C`] RH_MARGINAL_WITT_PACKING_PULLBACK) THEN
  EXISTS_TAC `U:A ring` THEN
  EXISTS_TAC
   `\k (x:num->A). ring_sum U {i | i <= k}
                    (\i. ring_mul U (ring_of_num U (q EXP i))
                           (ring_pow U (x i) (q EXP (k - i))))` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_0; POLY_EXTEND; RING_SUM;
               COND_RAND; WITT_GHOST_ZERO;
               WITT_ADD_POLY_GHOST; WITT_MUL_POLY_GHOST;
               RH_MARGINAL_WITT_PACKING_NEGONE_IN;
               RH_MARGINAL_WITT_PACKING_NEGONE_GHOST; PRIME_IMP_NZ] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    GEN_TAC THEN
    MP_TAC(ISPECL [`U:A ring`; `q:num`; `ring_1 U:A`; `k:num`]
      WITT_GHOST_TEICHMULLER) THEN
    ASM_SIMP_TAC[RING_1; RING_POW_ONE; COND_RAND; PRIME_IMP_NZ];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!r x:A. x IN ring_carrier r
              ==> ring_mul r (ring_neg r (ring_1 r)) x = ring_neg r x`) THEN
    REWRITE_TAC[RING_SUM];
    ASM_SMT_TAC[FUN_EQ_THM; WITT_GHOST_INJECTIVE; PRIME_IMP_NZ]]);;

let RH_MARGINAL_WITT_PACKING_LIFT = prove
 (`!r:A ring.
        ?(U:((A->num)->int) ring) ev g.
          integral_domain U /\ ring_char U = 0 /\
          ring_homomorphism(U,r) ev /\
          !a. a IN ring_carrier r ==> g a IN ring_carrier U /\ ev(g a) = a`,
  GEN_TAC THEN MAP_EVERY EXISTS_TAC
   [`poly_ring integer_ring (:A)`;
    `poly_extend (integer_ring,r) (ring_of_int r)
       (\a:A. if a IN ring_carrier r then a else ring_0 r)`;
    `poly_var integer_ring:A->(A->num)->int`] THEN
  ASM_SMT_TAC[INTEGRAL_DOMAIN_POLY_RING; INTEGRAL_DOMAIN_INTEGER_RING;
    RING_CHAR_POLY_RING; INTEGER_RING_CHAR; POLY_VAR_UNIV;
    RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
    RING_0; POLY_EXTEND_VAR]);;

let RH_MARGINAL_WITT_PACKING_FULL = prove
 (`!q (r:A ring).
        prime q
        ==> ring_carrier(rh_marginal_witt_packing_full q r) =
              {x | !i. x i IN ring_carrier r} /\
            ring_0(rh_marginal_witt_packing_full q r) = (\i. ring_0 r) /\
            ring_1(rh_marginal_witt_packing_full q r) =
              (\i. if i = 0 then ring_1 r else ring_0 r) /\
            ring_neg(rh_marginal_witt_packing_full q r) =
              (\x i. poly_extend (integer_ring,r) (ring_of_int r)
                       (\v. if FST v
                            then rh_marginal_witt_packing_negone q r (SND v)
                            else x(SND v))
                       (witt_mul_poly q i)) /\
            ring_add(rh_marginal_witt_packing_full q r) =
              (\x y i. poly_extend (integer_ring,r) (ring_of_int r)
                         (\v. if FST v then x(SND v) else y(SND v))
                         (witt_add_poly q i)) /\
            ring_mul(rh_marginal_witt_packing_full q r) =
              (\x y i. poly_extend (integer_ring,r) (ring_of_int r)
                         (\v. if FST v then x(SND v) else y(SND v))
                         (witt_mul_poly q i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_MARGINAL_WITT_PACKING_OPSPLIT THEN
  REWRITE_TAC[rh_marginal_witt_packing_full] THEN
  X_CHOOSE_THEN `U:((A->num)->int) ring`
   (X_CHOOSE_THEN `ev:((A->num)->int)->A`
     (X_CHOOSE_THEN `g:A->(A->num)->int` STRIP_ASSUME_TAC))
   (SPEC `r:A ring` RH_MARGINAL_WITT_PACKING_LIFT) THEN
  MP_TAC(ISPECL [`q:num`; `U:((A->num)->int) ring`]
    RH_MARGINAL_WITT_PACKING_FULL_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP RH_MARGINAL_WITT_PACKING_OPSPLIT) THEN
  MATCH_MP_TAC(INST_TYPE [`:num->(A->num)->int`,`:C`]
    RH_MARGINAL_WITT_PACKING_PUSHFORWARD) THEN
  EXISTS_TAC `rh_marginal_witt_packing_full q (U:((A->num)->int) ring)` THEN
  EXISTS_TAC
   `\(x:num->(A->num)->int) i. (ev:((A->num)->int)->A) (x i)` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:num->A` THEN EQ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_TAC THEN EXISTS_TAC `\i. (g:A->(A->num)->int) ((x:num->A) i)` THEN
      ASM_SIMP_TAC[FUN_EQ_THM]];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[COND_RAND];
    X_GEN_TAC `x:num->(A->num)->int` THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL [`q:num`; `U:((A->num)->int) ring`; `r:A ring`;
                   `ev:((A->num)->int)->A`;
                   `rh_marginal_witt_packing_negone q (U:((A->num)->int) ring)`;
                   `x:num->(A->num)->int`; `i:num`]
      WITT_MUL_POLY_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[RH_MARGINAL_WITT_PACKING_NEGONE_IN] THEN
    DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_NEGONE_HOM];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    MATCH_MP_TAC WITT_ADD_POLY_HOMOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    MATCH_MP_TAC WITT_MUL_POLY_HOMOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[]]);;

let RH_MARGINAL_WITT_PACKING_TRUNC_ADD = prove
 (`!q e (r:A ring) X Y.
        prime q /\ (!i. X i IN ring_carrier r) /\ (!i. Y i IN ring_carrier r)
        ==> RESTRICTION {i | i < e}
              (ring_add (rh_marginal_witt_packing_full q r) X Y) =
            rh_marginal_witt_packing_witt_add q e r
              (RESTRICTION {i | i < e} X) (RESTRICTION {i | i < e} Y)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL;
    rh_marginal_witt_packing_witt_add; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC WITT_ADD_POLY_LOCAL THEN ASM_SMT_TAC[RESTRICTION]);;

let RH_MARGINAL_WITT_PACKING_TRUNC_MUL = prove
 (`!q e (r:A ring) X Y.
        prime q /\ (!i. X i IN ring_carrier r) /\ (!i. Y i IN ring_carrier r)
        ==> RESTRICTION {i | i < e}
              (ring_mul (rh_marginal_witt_packing_full q r) X Y) =
            rh_marginal_witt_packing_witt_mul q e r
              (RESTRICTION {i | i < e} X) (RESTRICTION {i | i < e} Y)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL;
    rh_marginal_witt_packing_witt_mul; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC WITT_MUL_POLY_LOCAL THEN ASM_SMT_TAC[RESTRICTION]);;

let RH_MARGINAL_WITT_PACKING_TRUNC_IMAGE = prove
 (`!e (r:A ring).
        IMAGE (RESTRICTION {i | i < e}) {x:num->A | !i. x i IN ring_carrier r} =
        rh_marginal_witt_packing_witt_carrier e r`,
  REWRITE_TAC[rh_marginal_witt_packing_witt_carrier; EXTENSION; IN_IMAGE;
              IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[IN; RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    STRIP_TAC THEN EXISTS_TAC `\i. if i < e then (x:num->A) i else ring_0 r`
      THEN
    CONJ_TAC THENL
     [MP_TAC(REWRITE_RULE[IN] (REWRITE_RULE[IN_ELIM_THM]
        (ISPECL [`{i:num | i < e}`; `x:num->A`] IN_EXTENSIONAL))) THEN
      ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION];
      ASM_SMT_TAC[RING_0]]]);;

let RH_MARGINAL_WITT_PACKING_TRUNC_NEG = prove
 (`!q e (r:A ring) X.
        prime q /\ (!i. X i IN ring_carrier r)
        ==> rh_marginal_witt_packing_witt_neg q e r
              (RESTRICTION {i | i < e} X) =
            RESTRICTION {i | i < e}
              (ring_neg (rh_marginal_witt_packing_full q r) X)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_marginal_witt_packing_witt_neg] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:num->A` THEN
  ABBREV_TAC `W = rh_marginal_witt_packing_full q (r:A ring)` THEN
  SUBGOAL_THEN `ring_carrier W = {x:num->A | !i. x i IN ring_carrier r}`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!A B. A IN ring_carrier W /\ B IN ring_carrier W
          ==> RESTRICTION {i | i < e} (ring_add W A B) =
              rh_marginal_witt_packing_witt_add q e r
                (RESTRICTION {i | i < e} A) (RESTRICTION {i | i < e}
                  (B:num->A))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN EXPAND_TAC "W" THEN
    MATCH_MP_TAC RH_MARGINAL_WITT_PACKING_TRUNC_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_marginal_witt_packing_witt_zero e (r:A ring) =
    RESTRICTION {i | i < e} (ring_0 W)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_MARGINAL_WITT_PACKING_FULL;
     rh_marginal_witt_packing_witt_zero];
    ALL_TAC] THEN
  SUBGOAL_THEN `(X:num->A) IN ring_carrier W` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[GSYM(SPEC_ALL RH_MARGINAL_WITT_PACKING_TRUNC_IMAGE);
    GSYM(ASSUME `ring_carrier W = {x:num->A | !i. x i IN ring_carrier r}`)] THEN
  EQ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    ASM_SMT_TAC[RING_ADD_ASSOC; RING_NEG; RING_ADD_LNEG; RING_ADD_LZERO;
      RING_ADD];
    ASM_SMT_TAC[FUN_IN_IMAGE; RING_NEG; RING_ADD_RNEG]]);;

let RH_MARGINAL_WITT_PACKING_WITT = prove
 (`!q e (r:A ring).
        prime q
        ==> ring_carrier(rh_marginal_witt_packing_witt q e r) =
            rh_marginal_witt_packing_witt_carrier e r /\
            ring_0(rh_marginal_witt_packing_witt q e r) =
            rh_marginal_witt_packing_witt_zero e r /\
            ring_1(rh_marginal_witt_packing_witt q e r) =
            rh_marginal_witt_packing_witt_one e r /\
            ring_neg(rh_marginal_witt_packing_witt q e r) =
            rh_marginal_witt_packing_witt_neg q e r /\
            ring_add(rh_marginal_witt_packing_witt q e r) =
            rh_marginal_witt_packing_witt_add q e r /\
            ring_mul(rh_marginal_witt_packing_witt q e r) =
            rh_marginal_witt_packing_witt_mul q e r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_MARGINAL_WITT_PACKING_OPSPLIT THEN
  REWRITE_TAC[rh_marginal_witt_packing_witt] THEN
  MATCH_MP_TAC(INST_TYPE [`:num->A`,`:C`]
    RH_MARGINAL_WITT_PACKING_PUSHFORWARD) THEN
  EXISTS_TAC `rh_marginal_witt_packing_full q (r:A ring)` THEN
  EXISTS_TAC `RESTRICTION {i:num | i < e}:(num->A)->(num->A)` THEN
  ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL; IN_ELIM_THM;
    RH_MARGINAL_WITT_PACKING_TRUNC_IMAGE; rh_marginal_witt_packing_witt_zero;
    rh_marginal_witt_packing_witt_one; RH_MARGINAL_WITT_PACKING_TRUNC_NEG;
    RH_MARGINAL_WITT_PACKING_TRUNC_ADD; RH_MARGINAL_WITT_PACKING_TRUNC_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The coefficientwise map and the truncated Teichmuller map.                *)
(* ------------------------------------------------------------------------- *)

let rh_marginal_witt_packing_map = new_definition
 `rh_marginal_witt_packing_map (e:num) (f:A->B) (x:num->A) =
        RESTRICTION {i | i < e} (\i. f (x i))`;;

let rh_marginal_witt_packing_teich = new_definition
 `rh_marginal_witt_packing_teich (q:num) (e:num) (r:A ring) (x:A) =
        RESTRICTION {i | i < e} (\i. if i = 0 then x else ring_0 r)`;;

let RH_MARGINAL_WITT_PACKING_COEFF_MAP = prove
 (`!e (f:A->B) x i. i < e ==> rh_marginal_witt_packing_map e f x i = f (x i)`,
  SIMP_TAC[rh_marginal_witt_packing_map; RESTRICTION; IN_ELIM_THM]);;

let RH_MARGINAL_WITT_PACKING_EXT = prove
 (`!e (r:A ring) x.
        x IN rh_marginal_witt_packing_witt_carrier e r
        ==> ?X. (!i. X i IN ring_carrier r) /\ RESTRICTION {i | i < e} X = x`,
  ASM_SMT_TAC[RH_MARGINAL_WITT_PACKING_TRUNC_IMAGE; IN_IMAGE]);;

let RH_MARGINAL_WITT_PACKING_MAP_RESTRICT = prove
 (`!e (f:A->B) z.
        rh_marginal_witt_packing_map e f (RESTRICTION {i | i < e} z) =
        RESTRICTION {i | i < e} (\i. f (z i))`,
  SIMP_TAC[rh_marginal_witt_packing_map; RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_MARGINAL_WITT_PACKING_MAP_HOM = prove
 (`!q e (r:A ring) (s:B ring) f.
        prime q /\ ring_homomorphism(r,s) f
        ==> ring_homomorphism(rh_marginal_witt_packing_witt q e r,
                              rh_marginal_witt_packing_witt q e s)
                             (rh_marginal_witt_packing_map e f)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM;
    RH_MARGINAL_WITT_PACKING_WITT] THEN
  SUBGOAL_THEN `!z:A. z IN ring_carrier r ==> (f:A->B) z IN ring_carrier s`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; rh_marginal_witt_packing_witt_carrier;
      IN_CARTESIAN_PRODUCT; rh_marginal_witt_packing_map;
      REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    REWRITE_TAC[rh_marginal_witt_packing_witt_one;
                RH_MARGINAL_WITT_PACKING_MAP_RESTRICT;
                RESTRICTION_EXTENSION] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1];
    ALL_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_WITT_PACKING_EXT) THEN
  MP_TAC(ISPECL [`e:num`; `r:A ring`; `y:num->A`]
    RH_MARGINAL_WITT_PACKING_EXT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y:num->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  DISCH_THEN(X_CHOOSE_THEN `X:num->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  ASM_SIMP_TAC[GSYM RH_MARGINAL_WITT_PACKING_TRUNC_ADD;
               GSYM RH_MARGINAL_WITT_PACKING_TRUNC_MUL;
               RH_MARGINAL_WITT_PACKING_MAP_RESTRICT] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL; FUN_EQ_THM] THEN
  X_GEN_TAC `i:num` THEN
  FIRST(map MATCH_MP_TAC
   [WITT_ADD_POLY_HOMOMORPHIC_IMAGE; WITT_MUL_POLY_HOMOMORPHIC_IMAGE]) THEN
  ASM_REWRITE_TAC[]);;

let RH_MARGINAL_WITT_PACKING_FULL_TEICH_MUL = prove
 (`!q (r:A ring) x y.
        prime q /\ x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_mul (rh_marginal_witt_packing_full q r)
              (\i. if i = 0 then x else ring_0 r)
              (\i. if i = 0 then y else ring_0 r) =
            (\i. if i = 0 then ring_mul r x y else ring_0 r)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL] THEN
  X_CHOOSE_THEN `U:((A->num)->int) ring`
   (X_CHOOSE_THEN `ev:((A->num)->int)->A`
     (X_CHOOSE_THEN `g:A->(A->num)->int` STRIP_ASSUME_TAC))
   (SPEC `r:A ring` RH_MARGINAL_WITT_PACKING_LIFT) THEN
  ABBREV_TAC `X = (g:A->(A->num)->int) x` THEN
  ABBREV_TAC `Y = (g:A->(A->num)->int) y` THEN
  SUBGOAL_THEN
   `(X:(A->num)->int) IN ring_carrier U /\ (Y:(A->num)->int) IN ring_carrier U
     /\
    (ev:((A->num)->int)->A) X = x /\ ev Y = y`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X"; "Y"] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. poly_extend (integer_ring,U) (ring_of_int U)
          (\v. if FST v then (if SND v = 0 then X else ring_0 U)
               else (if SND v = 0 then Y else ring_0 U))
          (witt_mul_poly q i) =
        (if i = 0 then ring_mul U X Y else ring_0 U):(A->num)->int`
  ASSUME_TAC THENL
   [MATCH_MP_TAC WITT_GHOST_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`U:((A->num)->int) ring`; `q:num`] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; POLY_EXTEND] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_0];
      ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN
    MP_TAC(ISPECL [`q:num`; `U:((A->num)->int) ring`;
                   `\i. if i = 0 then X else ring_0 U:(A->num)->int`;
                   `\i. if i = 0 then Y else ring_0 U:(A->num)->int`; `k:num`]
      WITT_MUL_POLY_GHOST) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[WITT_GHOST_TEICHMULLER; PRIME_IMP_NZ; RING_MUL; RING_MUL_POW];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `ev:((A->num)->int)->A` o SPEC `i:num`) THEN
  MP_TAC(ISPECL [`q:num`; `U:((A->num)->int) ring`; `r:A ring`;
                 `ev:((A->num)->int)->A`;
                 `\i. if i = 0 then X else ring_0 U:(A->num)->int`;
                 `\i. if i = 0 then Y else ring_0 U:(A->num)->int`; `i:num`]
    WITT_MUL_POLY_HOMOMORPHIC_IMAGE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(MESON[] `(a:A) = b /\ (c:A) = d ==> a = c ==> b = d`) THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    REPEAT(COND_CASES_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_0]);
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_MUL]]);;

let RH_MARGINAL_WITT_PACKING_TEICH = prove
 (`!q e (r:A ring).
        prime q
        ==> (!x. x IN ring_carrier r
                 ==> rh_marginal_witt_packing_teich q e r x IN
                     ring_carrier(rh_marginal_witt_packing_witt q e r)) /\
            rh_marginal_witt_packing_teich q e r (ring_0 r) =
            ring_0(rh_marginal_witt_packing_witt q e r) /\
            rh_marginal_witt_packing_teich q e r (ring_1 r) =
            ring_1(rh_marginal_witt_packing_witt q e r) /\
            (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> rh_marginal_witt_packing_teich q e r (ring_mul r x y) =
                       ring_mul (rh_marginal_witt_packing_witt q e r)
                         (rh_marginal_witt_packing_teich q e r x)
                         (rh_marginal_witt_packing_teich q e r y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_WITT] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_marginal_witt_packing_teich;
                rh_marginal_witt_packing_witt_carrier; IN_CARTESIAN_PRODUCT;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SMT_TAC[RESTRICTION; RING_0];
    REWRITE_TAC[rh_marginal_witt_packing_teich;
                rh_marginal_witt_packing_witt_zero; COND_ID];
    REWRITE_TAC[rh_marginal_witt_packing_teich;
                rh_marginal_witt_packing_witt_one];
    REPEAT STRIP_TAC THEN REWRITE_TAC[rh_marginal_witt_packing_teich] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`q:num`; `e:num`; `r:A ring`;
      `\i. if i = 0 then (x:A) else ring_0 r`;
      `\i. if i = 0 then (y:A) else ring_0 r`]
     RH_MARGINAL_WITT_PACKING_TRUNC_MUL)) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_0];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL_TEICH_MUL]]);;

let RH_MARGINAL_WITT_PACKING_MAP_TEICH = prove
 (`!q e (r:A ring) (s:B ring) f x.
        ring_homomorphism(r,s) f /\ x IN ring_carrier r
        ==> rh_marginal_witt_packing_map e f
              (rh_marginal_witt_packing_teich q e r x) =
            rh_marginal_witt_packing_teich q e s (f x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_marginal_witt_packing_map; rh_marginal_witt_packing_teich;
              RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RESTRICTION; RING_HOMOMORPHISM_0]);;

(* ------------------------------------------------------------------------- *)
(* Witt grids and their existence.                                           *)
(* ------------------------------------------------------------------------- *)

let rh_marginal_witt_packing_grid = new_definition
 `rh_marginal_witt_packing_grid (q:num) (e:num) (n:num) (k:A ring)
                                (grid:A->bool) (enc:(num->int)->num->A) <=>
        prime q /\ field k /\
        FINITE grid /\ grid SUBSET ring_carrier k /\ CARD grid = q EXP n /\
        (!x y. x IN grid /\ y IN grid /\ ~(x = y)
               ==> ring_pow k (ring_sub k x y) (q EXP n - 1) = ring_1 k) /\
        group_homomorphism
          (product_group {i | i < n}
             (\i. ring_additive_group (integer_mod_ring (q EXP e))),
           ring_additive_group (rh_marginal_witt_packing_witt q e k)) enc /\
        (!x y. x IN group_carrier
                      (product_group {i | i < n}
                         (\i. ring_additive_group
                                (integer_mod_ring (q EXP e)))) /\
               y IN group_carrier
                      (product_group {i | i < n}
                         (\i. ring_additive_group
                                (integer_mod_ring (q EXP e)))) /\
               enc x = enc y
               ==> x = y) /\
        (!x i. x IN group_carrier
                      (product_group {i | i < n}
                         (\i. ring_additive_group
                                (integer_mod_ring (q EXP e)))) /\
               i < e
               ==> enc x i IN grid) /\
        (!y. y IN ring_carrier (rh_marginal_witt_packing_witt q e k) /\
             (!i. i < e ==> y i IN grid)
             ==> ?x. x IN group_carrier
                            (product_group {i | i < n}
                               (\i. ring_additive_group
                                      (integer_mod_ring (q EXP e)))) /\
                     enc x = y)`;;

let RH_MARGINAL_WITT_PACKING_FULL_MAP_HOM = prove
 (`!q (r:A ring) (s:B ring) f.
        prime q /\ ring_homomorphism(r,s) f
        ==> ring_homomorphism(rh_marginal_witt_packing_full q r,
                              rh_marginal_witt_packing_full q s)
                             (\y i. f (y i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM;
    RH_MARGINAL_WITT_PACKING_FULL; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC WITT_ADD_POLY_HOMOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC WITT_MUL_POLY_HOMOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[]]);;

let RH_MARGINAL_WITT_PACKING_GHOST_OF_NUM = prove
 (`!q (r:A ring) N k.
        prime q
        ==> ring_sum r {i | i <= k}
              (\i. ring_mul r (ring_of_num r (q EXP i))
                     (ring_pow r
                        (ring_of_num (rh_marginal_witt_packing_full q r) N i)
                        (q EXP (k - i)))) =
            ring_of_num r N`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[ring_of_num; RH_MARGINAL_WITT_PACKING_FULL; WITT_GHOST_ZERO;
                 PRIME_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[ring_of_num] THEN
  SUBGOAL_THEN
   `ring_of_num (rh_marginal_witt_packing_full q (r:A ring)) N IN
    ring_carrier(rh_marginal_witt_packing_full q r)`
  MP_TAC THENL [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL; IN_ELIM_THM] THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WITT_ADD_POLY_GHOST o lhand o snd) THEN
  ASM_SMT_TAC[RING_0; RING_1; WITT_GHOST_TEICHMULLER; PRIME_IMP_NZ;
    RING_POW_ONE]);;

let RH_MARGINAL_WITT_PACKING_FULL_P_MUL_DOMAIN = prove
 (`!q (U:A ring) Y.
        prime q /\ integral_domain U /\ ring_char U = 0 /\
        (!i. Y i IN ring_carrier U)
        ==> ring_mul (rh_marginal_witt_packing_full q U)
              (ring_of_num (rh_marginal_witt_packing_full q U) q) Y =
            (\i. poly_extend (integer_ring,U) (ring_of_int U)
                   (\j. if j = 0 then ring_0 U else Y (j - 1))
                   (witt_frobenius_poly q i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num (rh_marginal_witt_packing_full q (U:A ring)) q IN
    ring_carrier(rh_marginal_witt_packing_full q U)`
  MP_TAC THENL [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL; IN_ELIM_THM] THEN
  ABBREV_TAC `N = ring_of_num (rh_marginal_witt_packing_full q (U:A ring)) q`
    THEN
  DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN MATCH_MP_TAC WITT_GHOST_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC [`U:A ring`; `q:num`] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; POLY_EXTEND] THEN
  X_GEN_TAC `k:num` THEN
  ASM_SIMP_TAC[WITT_MUL_POLY_GHOST] THEN
  EXPAND_TAC "N" THEN ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_GHOST_OF_NUM] THEN
  MP_TAC(ISPECL [`q:num`; `U:A ring`;
                 `\j. if j = 0 then ring_0 U else (Y:num->A) (j - 1)`; `k:num`]
    WITT_FROBENIUS_POLY_GHOST) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[WITT_GHOST_SHIFT; PRIME_IMP_NZ; ADD_EQ_0; ARITH_EQ; ADD_SUB]);;

let RH_MARGINAL_WITT_PACKING_FULL_P_MUL = prove
 (`!q (r:A ring) Y.
        prime q /\ (!i. Y i IN ring_carrier r)
        ==> ring_mul (rh_marginal_witt_packing_full q r)
              (ring_of_num (rh_marginal_witt_packing_full q r) q) Y =
            (\i. poly_extend (integer_ring,r) (ring_of_int r)
                   (\j. if j = 0 then ring_0 r else Y (j - 1))
                   (witt_frobenius_poly q i))`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `U:((A->num)->int) ring`
   (X_CHOOSE_THEN `ev:((A->num)->int)->A`
     (X_CHOOSE_THEN `g:A->(A->num)->int` STRIP_ASSUME_TAC))
   (SPEC `r:A ring` RH_MARGINAL_WITT_PACKING_LIFT) THEN
  MP_TAC(ISPECL [`q:num`; `U:((A->num)->int) ring`; `r:A ring`;
                 `ev:((A->num)->int)->A`]
    RH_MARGINAL_WITT_PACKING_FULL_MAP_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `h = \(y:num->(A->num)->int) (i:num). (ev:((A->num)->int)->A) (y i)` THEN
  DISCH_THEN(LABEL_TAC "H") THEN
  SUBGOAL_THEN
   `?Z. (!i. (Z:num->(A->num)->int) i IN ring_carrier U) /\
        (!i. (ev:((A->num)->int)->A) (Z i) = (Y:num->A) i) /\
        Z IN ring_carrier(rh_marginal_witt_packing_full q U) /\
        (h:(num->(A->num)->int)->num->A) Z = Y`
  (X_CHOOSE_THEN `Z:num->(A->num)->int` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `\i. (g:A->(A->num)->int) ((Y:num->A) i)` THEN
    EXPAND_TAC "h" THEN
    ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL; IN_ELIM_THM; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `U:((A->num)->int) ring`; `Z:num->(A->num)->int`]
    RH_MARGINAL_WITT_PACKING_FULL_P_MUL_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `h:(num->(A->num)->int)->num->A`) THEN
  USE_THEN "H" (fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th; RING_OF_NUM]) THEN
  DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "h" THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  MP_TAC(ISPECL [`q:num`; `U:((A->num)->int) ring`; `r:A ring`;
                 `ev:((A->num)->int)->A`;
                 `\j. if j = 0 then ring_0 U
                      else (Z:num->(A->num)->int) (j - 1)`;
                 `i:num`]
    WITT_FROBENIUS_POLY_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[COND_RAND; RING_HOMOMORPHISM_0]);;

let RH_MARGINAL_WITT_PACKING_FULL_P_POW_CHAR = prove
 (`!q (r:A ring) Y m i.
        prime q /\ ring_char r = q /\ (!i. Y i IN ring_carrier r)
        ==> ring_mul (rh_marginal_witt_packing_full q r)
              (ring_of_num (rh_marginal_witt_packing_full q r) (q EXP m)) Y i =
            if i < m then ring_0 r else ring_pow r (Y (i - m)) (q EXP m)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`i:num`; `m:num`] THEN
  INDUCT_TAC THEN REPEAT STRIP_TAC THEN
  (SUBGOAL_THEN
    `!Z. Z IN ring_carrier(rh_marginal_witt_packing_full q r) <=>
         !j. (Z:num->A) j IN ring_carrier r`
   (LABEL_TAC "car") THENL
    [ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL; IN_ELIM_THM]; ALL_TAC]) THENL
   [ASM_SIMP_TAC[EXP; RING_OF_NUM_1; RING_MUL_LID; LT; SUB_0; RING_POW_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `Y' = ring_mul (rh_marginal_witt_packing_full q r)
           (ring_of_num (rh_marginal_witt_packing_full q r) (q EXP m))
           (Y:num->A)` THEN
  SUBGOAL_THEN `!j. (Y':num->A) j IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (rh_marginal_witt_packing_full q r)
      (ring_of_num (rh_marginal_witt_packing_full q r) (q EXP SUC m)) Y =
    ring_mul (rh_marginal_witt_packing_full q r)
      (ring_of_num (rh_marginal_witt_packing_full q r) q) (Y':num->A)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[EXP; RING_OF_NUM_MUL; RING_MUL_ASSOC; RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL_P_MUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WITT_FROBENIUS_POLY_CHAR o lhand o snd)
    THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RING_POW_ZERO; PRIME_IMP_NZ; RING_POW_POW; EXP]);;

let RH_MARGINAL_WITT_PACKING_TRUNC_HOM = prove
 (`!q e (r:A ring).
        prime q
        ==> ring_homomorphism(rh_marginal_witt_packing_full q r,
                              rh_marginal_witt_packing_witt q e r)
                             (RESTRICTION {i | i < e})`,
  ASM_SIMP_TAC[RING_HOMOMORPHISM; RH_MARGINAL_WITT_PACKING_WITT;
    RH_MARGINAL_WITT_PACKING_TRUNC_IMAGE; RH_MARGINAL_WITT_PACKING_FULL;
    SUBSET_REFL; IN_ELIM_THM; rh_marginal_witt_packing_witt_one;
    RH_MARGINAL_WITT_PACKING_TRUNC_ADD; RH_MARGINAL_WITT_PACKING_TRUNC_MUL]);;

let RH_MARGINAL_WITT_PACKING_WITT_EQ = prove
 (`!e (r:A ring) x y.
        x IN rh_marginal_witt_packing_witt_carrier e r /\
        y IN rh_marginal_witt_packing_witt_carrier e r /\
        (!i. i < e ==> x i = y i)
        ==> x = y`,
  ASM_SMT_TAC[rh_marginal_witt_packing_witt_carrier;
    CARTESIAN_PRODUCT_EQ_MEMBERS]);;

let RH_MARGINAL_WITT_PACKING_WITT_P_POW_CHAR = prove
 (`!q e (r:A ring) y m i.
        prime q /\ ring_char r = q /\
        y IN ring_carrier(rh_marginal_witt_packing_witt q e r) /\ i < e
        ==> ring_mul (rh_marginal_witt_packing_witt q e r)
              (ring_of_num (rh_marginal_witt_packing_witt q e r) (q EXP m))
              y i =
            if i < m then ring_0 r else ring_pow r (y (i - m)) (q EXP m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:num`; `r:A ring`; `y:num->A`]
    RH_MARGINAL_WITT_PACKING_EXT) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[RH_MARGINAL_WITT_PACKING_WITT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y:num->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_WITT_PACKING_TRUNC_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
    RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
  SUBGOAL_THEN `(Y:num->A) IN ring_carrier(rh_marginal_witt_packing_full q r)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL; IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
    (MATCH_MP RING_HOMOMORPHISM_MUL th)
    (CONJ (ISPECL [`rh_marginal_witt_packing_full q (r:A ring)`;
                   `q EXP m`] RING_OF_NUM)
          (ASSUME `(Y:num->A) IN ring_carrier(rh_marginal_witt_packing_full q
            r)`)))]) THEN
  ASM_SMT_TAC[RESTRICTION; RH_MARGINAL_WITT_PACKING_FULL_P_POW_CHAR]);;

let RH_MARGINAL_WITT_PACKING_ADD_POLY_ZERO = prove
 (`!q (r:A ring) x y.
        prime q /\ x 0 IN ring_carrier r /\ y 0 IN ring_carrier r
        ==> poly_extend (integer_ring,r) (ring_of_int r)
              (\v. if FST v then x(SND v) else y(SND v)) (witt_add_poly q 0) =
            ring_add r (x 0) (y 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `r:A ring`; `x:num->A`; `y:num->A`;
                 `\j. if j = 0 then (x:num->A) 0 else ring_0 r`;
                 `\j. if j = 0 then (y:num->A) 0 else ring_0 r`;
                 `0`] WITT_ADD_POLY_LOCAL) THEN
  ASM_REWRITE_TAC[LE] THEN ANTS_TAC THENL
   [GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WITT_ADD_POLY_0 o lhand o snd) THEN
  ASM_SMT_TAC[RING_0]);;

let RH_MARGINAL_WITT_PACKING_MUL_POLY_ZERO = prove
 (`!q (r:A ring) x y.
        prime q /\ x 0 IN ring_carrier r /\ y 0 IN ring_carrier r
        ==> poly_extend (integer_ring,r) (ring_of_int r)
              (\v. if FST v then x(SND v) else y(SND v)) (witt_mul_poly q 0) =
            ring_mul r (x 0) (y 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `r:A ring`; `x:num->A`; `y:num->A`;
                 `\j. if j = 0 then (x:num->A) 0 else ring_0 r`;
                 `\j. if j = 0 then (y:num->A) 0 else ring_0 r`;
                 `0`] WITT_MUL_POLY_LOCAL) THEN
  ASM_REWRITE_TAC[LE] THEN ANTS_TAC THENL
   [GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WITT_MUL_POLY_0 o lhand o snd) THEN
  ASM_SMT_TAC[RING_0]);;

let RH_MARGINAL_WITT_PACKING_COEFF0_HOM = prove
 (`!q e (r:A ring).
        prime q /\ ~(e = 0)
        ==> ring_homomorphism(rh_marginal_witt_packing_witt q e r, r)
                             (\y. y 0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM;
    RH_MARGINAL_WITT_PACKING_WITT; rh_marginal_witt_packing_witt_carrier;
    IN_CARTESIAN_PRODUCT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
    rh_marginal_witt_packing_witt_one; rh_marginal_witt_packing_witt_add;
    rh_marginal_witt_packing_witt_mul; RESTRICTION] THEN
  ASM_SMT_TAC[RH_MARGINAL_WITT_PACKING_ADD_POLY_ZERO;
    RH_MARGINAL_WITT_PACKING_MUL_POLY_ZERO]);;

let RH_MARGINAL_WITT_PACKING_WITT_CHAR = prove
 (`!q e (r:A ring).
        prime q /\ ring_char r = q
        ==> ring_of_num (rh_marginal_witt_packing_witt q e r) (q EXP e) =
            ring_0 (rh_marginal_witt_packing_witt q e r)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_MARGINAL_WITT_PACKING_WITT_EQ THEN
  MAP_EVERY EXISTS_TAC [`e:num`; `r:A ring`] THEN
  REWRITE_TAC[GSYM(MATCH_MP RH_MARGINAL_WITT_PACKING_WITT (ASSUME `prime q`));
    RING_OF_NUM; RING_0] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_of_num (rh_marginal_witt_packing_witt q e (r:A ring)) (q EXP e) =
    ring_mul (rh_marginal_witt_packing_witt q e r)
      (ring_of_num (rh_marginal_witt_packing_witt q e r) (q EXP e))
      (ring_1 (rh_marginal_witt_packing_witt q e r))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_MUL_RID; RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_WITT_P_POW_CHAR; RING_1;
    RH_MARGINAL_WITT_PACKING_WITT; rh_marginal_witt_packing_witt_zero;
    RESTRICTION; IN_ELIM_THM]);;

let RH_MARGINAL_WITT_PACKING_RING_OF_INT_REM = prove
 (`!(r:A ring) N x.
        ring_of_num r N = ring_0 r
        ==> ring_of_int r (x rem &N) = ring_of_int r x`,
  ASM_SMT_TAC[INT_REM_DIV; RING_OF_INT_SUB; RING_OF_INT_MUL; RING_OF_INT_OF_NUM;
    RING_MUL_RZERO; RING_OF_INT; RING_SUB_RZERO]);;

let RH_MARGINAL_WITT_PACKING_FINITE_SUBFIELD = prove
 (`!q n (k:A ring).
        prime q /\ field k /\ algebraically_closed_field k /\
        ring_char k = q /\ ~(n = 0)
        ==> ?grid bb.
              FINITE grid /\ grid SUBSET ring_carrier k /\
              CARD grid = q EXP n /\
              grid = {x | x IN ring_carrier k /\ ring_pow k x (q EXP n) = x} /\
              (!j. j < n ==> bb j IN grid) /\
              (!d. ring_sum k {j | j < n}
                     (\j. ring_mul k (ring_of_int k (d j)) (bb j)) =
                   ring_0 k
                   ==> !j. j < n ==> &q divides d j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_FINITE_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `S = {x | x IN ring_carrier k /\ ring_pow k x (q EXP n) = (x:A)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(S:A->bool) /\ CARD S = q EXP n /\
                S SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[HAS_SIZE]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[HAS_SIZE]; ALL_TAC] THEN
    EXPAND_TAC "S" THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `l = subfield_generated k (S:A->bool)` THEN
  SUBGOAL_THEN
   `ring_carrier l = (S:A->bool) /\ field l /\
    ring_0 l = ring_0 (k:A ring) /\ ring_mul l = ring_mul k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; FIELD_SUBFIELD_GENERATED;
     SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(integer_mod_ring q,l:A ring) (ring_of_int k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ;
      RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL; SUBSET;
      FORALL_IN_IMAGE] THEN X_GEN_TAC `c:int` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`] RING_ENDOMORPHISM_FROBENIUS_ITERATE)
      THEN
    ASM_REWRITE_TAC[ring_endomorphism] THEN
    DISCH_THEN(MP_TAC o SPEC `c:int` o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT)
      THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM(ASSUME
      `{x | x IN ring_carrier k /\ ring_pow k x (q EXP n) = (x:A)} = S`)] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(integer_mod_ring q,l:A ring) (ring_of_int k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; FIELD_INTEGER_MOD_RING;
     FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; RING_1; RING_HOMOMORPHISM_1; field];
    ALL_TAC] THEN
  SUBGOAL_THEN `extension_degree(integer_mod_ring q,l:A ring) (ring_of_int k)
    = n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EXTENSION_DEGREE; CARD_INTEGER_MOD_RING; PRIME_IMP_NZ;
     EQ_EXP; PRIME_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_int (k:A ring)`; `integer_mod_ring q`; `l:A ring`]
    RING_BASIS_EXISTS) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:A->bool`) THEN
  SUBGOAL_THEN `FINITE (b:A->bool) /\ CARD b = n` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; RING_BASIS_IMP_SUBSET;
      EXTENSION_DEGREE_EQ_CARD_BASIS; FIELD_INTEGER_MOD_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:A->bool`; `n:num`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!i. i < n ==> (g:num->A) i IN S) /\
    (!i j. i < n /\ j < n /\ g i = g j ==> i = j) /\
    IMAGE g {i | i < n} = b`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_BASIS_IMP_SUBSET];
      ASM_SMT_TAC[];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_int (k:A ring)`; `integer_mod_ring q`; `l:A ring`;
                 `n:num`; `g:num->A`] FREE_BASIS_INDEPENDENT_EQ) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN
  SUBGOAL_THEN `ring_independent (integer_mod_ring q,l) (ring_of_int (k:A
    ring)) b`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[ring_basis]; DISCH_TAC] THEN
  EXISTS_TAC `S:A->bool` THEN EXISTS_TAC `g:num->A` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `d:num->int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\j. (d:num->int) j rem &q`) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `!j. (d:num->int) j rem &q IN ring_carrier(integer_mod_ring q)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGER_MOD_RING; PRIME_IMP_NZ; LE_1; IN_ELIM_THM] THEN
    ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. ring_of_int k ((d:num->int) j rem &q) = ring_of_int (k:A
    ring) (d j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_MARGINAL_WITT_PACKING_RING_OF_INT_REM; RING_OF_NUM_CHAR];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand)
      (REWRITE_RULE[ASSUME `subfield_generated k (S:A->bool) = l`]
        (ISPECL [`k:A ring`; `S:A->bool`] RING_SUM_SUBFIELD_GENERATED)) o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ASM_SMT_TAC[INTEGER_MOD_RING; INT_REM_EQ_0]]);;

let RH_MARGINAL_WITT_PACKING_HOM_SUM = prove
 (`!(r:A ring) (r':B ring) h (s:K->bool) (c:K->int) b b'.
        ring_homomorphism(r,r') h /\ FINITE s /\
        (!j. j IN s ==> b j IN ring_carrier r /\ h(b j) = b' j)
        ==> h(ring_sum r s (\j. ring_mul r (ring_of_int r (c j)) (b j))) =
            ring_sum r' s (\j. ring_mul r' (ring_of_int r' (c j)) (b' j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `s:K->bool`;
                 `\j:K. ring_of_int (r:A ring) (c j)`; `b:K->A`]
    RING_HOMOMORPHISM_SUM_MUL) THEN
  ASM_SMT_TAC[RING_OF_INT; RING_SUM_EQ; RING_HOMOMORPHISM_RING_OF_INT]);;

let RH_MARGINAL_WITT_PACKING_KEY = prove
 (`!q e n (k:A ring) bb.
        prime q /\ field k /\ ring_char k = q /\
        (!j. j < n ==> bb j IN ring_carrier k) /\
        (!d. ring_sum k {j | j < n}
               (\j. ring_mul k (ring_of_int k (d j)) (bb j)) = ring_0 k
             ==> !j. j < n ==> &q divides d j)
        ==> !d. ring_sum (rh_marginal_witt_packing_witt q e k) {j | j < n}
                  (\j. ring_mul (rh_marginal_witt_packing_witt q e k)
                         (ring_of_int (rh_marginal_witt_packing_witt q e k)
                                      (d j))
                         (rh_marginal_witt_packing_teich q e k (bb j))) =
                ring_0 (rh_marginal_witt_packing_witt q e k)
                ==> !j. j < n ==> &(q EXP e) divides d j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `d:num->int` THEN
  DISCH_THEN(LABEL_TAC "sum") THEN
  SUBGOAL_THEN
   `!m. m <= e ==> !j. j < n ==> &(q EXP m) divides (d:num->int) j`
  (fun th -> MP_TAC(SPEC `e:num` th) THEN REWRITE_TAC[LE_REFL]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[EXP; int_divides] THEN MESON_TAC[INT_MUL_LID]; ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `!j. ?x. j < n ==> (d:num->int) j = &(q EXP m) * x`
  MP_TAC THENL
   [ASM_SMT_TAC[int_divides];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `d':num->int`)] THEN
  SUBGOAL_THEN `m < e /\ ~(e = 0)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `W = rh_marginal_witt_packing_witt q e (k:A ring)` THEN
  ABBREV_TAC
   `Z = ring_sum W {j | j < n}
          (\j. ring_mul W (ring_of_int W ((d':num->int) j))
                 (rh_marginal_witt_packing_teich q e k ((bb:num->A) j)))` THEN
  SUBGOAL_THEN `(Z:num->A) IN ring_carrier W` ASSUME_TAC THENL
   [EXPAND_TAC "Z" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> rh_marginal_witt_packing_teich q e k ((bb:num->A) j) IN
            ring_carrier W`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_MARGINAL_WITT_PACKING_TEICH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul W (ring_of_num W (q EXP m)) (Z:num->A) = ring_0 W`
  ASSUME_TAC THENL
   [REMOVE_THEN "sum" (SUBST1_TAC o SYM) THEN EXPAND_TAC "Z" THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_OF_NUM; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_MUL; RING_OF_INT];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SMT_TAC[RING_SUM_EQ; RING_OF_INT_MUL; RING_OF_INT_OF_NUM;
      RING_MUL_ASSOC; RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `e:num`; `k:A ring`; `Z:num->A`; `m:num`; `m:num`]
    RH_MARGINAL_WITT_PACKING_WITT_P_POW_CHAR) THEN
  ASM_REWRITE_TAC[LT_REFL; SUB_REFL] THEN
  SUBGOAL_THEN `ring_0 (W:(num->A) ring) m = ring_0 (k:A ring)` SUBST1_TAC THENL
   [EXPAND_TAC "W" THEN
    ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_WITT;
                 rh_marginal_witt_packing_witt_zero; RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `e:num`; `k:A ring`]
    RH_MARGINAL_WITT_PACKING_COEFF0_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(Z:num->A) 0 IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[FIELD_POW_EQ_0] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`W:(num->A) ring`; `k:A ring`; `\y:num->A. y 0`; `{j:num | j < n}`;
    `d':num->int`; `\j. rh_marginal_witt_packing_teich q e k ((bb:num->A) j)`;
    `bb:num->A`] RH_MARGINAL_WITT_PACKING_HOM_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  REWRITE_TAC[rh_marginal_witt_packing_teich; RESTRICTION; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[LE_1] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d':num->int`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `j:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[EXP; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INTEGER_RULE);;

let RH_MARGINAL_WITT_PACKING_CARTESIAN_FUNSPACE = prove
 (`!k (s:K->A->bool).
        cartesian_product k s =
        {f | (!i. i IN k ==> f i IN s i) /\ (!i. ~(i IN k) ==> f i = ARB)}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[IN_EXTENSIONAL; IN]);;

let RH_MARGINAL_WITT_PACKING_GRID_NONEMPTY = prove
 (`!q e n (k:A ring).
        prime q /\ field k /\ algebraically_closed_field k /\
        ring_char k = q /\ ~(n = 0)
        ==> ?grid enc. rh_marginal_witt_packing_grid q e n k grid enc`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_WITT_PACKING_FINITE_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `grid:A->bool`
    (X_CHOOSE_THEN `bb:num->A` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM] o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  SUBGOAL_THEN
   `!j. j < n ==> (bb:num->A) j IN ring_carrier k /\
                  ring_pow k (bb j) (q EXP n) = bb j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q EXP e = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num (rh_marginal_witt_packing_witt q e (k:A ring)) (q EXP e) =
    ring_0 (rh_marginal_witt_packing_witt q e k) /\
    rh_marginal_witt_packing_witt_carrier e k =
    ring_carrier (rh_marginal_witt_packing_witt q e k) /\
    (!j. j < n
         ==> rh_marginal_witt_packing_teich q e k ((bb:num->A) j) IN
             ring_carrier (rh_marginal_witt_packing_witt q e k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_MARGINAL_WITT_PACKING_WITT_CHAR;
     RH_MARGINAL_WITT_PACKING_TEICH; RH_MARGINAL_WITT_PACKING_WITT];
    ALL_TAC] THEN
  ABBREV_TAC `W = rh_marginal_witt_packing_witt q e (k:A ring)` THEN
  ABBREV_TAC
   `G = product_group {i | i < n}
          (\i. ring_additive_group (integer_mod_ring (q EXP e)))` THEN
  ABBREV_TAC
   `enc = \c:num->int. ring_sum W {j | j < n}
      (\j. ring_mul W (ring_of_int W (c j))
             (rh_marginal_witt_packing_teich q e k ((bb:num->A) j)))` THEN
  SUBGOAL_THEN
   `group_homomorphism (G,ring_additive_group W) (enc:(num->int)->num->A)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["enc"; "G"] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; PRODUCT_GROUP; RING_ADDITIVE_GROUP; SUBSET;
      FORALL_IN_IMAGE; RING_SUM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[INTEGER_MOD_RING] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum W {j | j < n}
        (\j. ring_add W
               (ring_mul W (ring_of_int W ((x:num->int) j))
                  (rh_marginal_witt_packing_teich q e k ((bb:num->A) j)))
               (ring_mul W (ring_of_int W ((y:num->int) j))
                  (rh_marginal_witt_packing_teich q e k (bb j))))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RESTRICTION;
       RH_MARGINAL_WITT_PACKING_RING_OF_INT_REM; RING_OF_INT_ADD;
       RING_ADD_RDISTRIB; RING_OF_INT];
      MATCH_MP_TAC RING_SUM_ADD THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_OF_INT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G /\
          (enc:(num->int)->num->A) x = enc y
          ==> x = y`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["enc"; "G"] THEN
    REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; IN_CARTESIAN_PRODUCT;
      INTEGER_MOD_RING; LE_1; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL RH_MARGINAL_WITT_PACKING_KEY) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `\j. (x:num->int) j - y j`) THEN REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sub W
          (ring_sum W {j | j < n}
            (\j. ring_mul W (ring_of_int W ((x:num->int) j))
                   (rh_marginal_witt_packing_teich q e k ((bb:num->A) j))))
          (ring_sum W {j | j < n}
            (\j. ring_mul W (ring_of_int W ((y:num->int) j))
                   (rh_marginal_witt_packing_teich q e k ((bb:num->A) j))))`
                     THEN
      CONJ_TAC THENL
       [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_OF_INT];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        ASM_SMT_TAC[RING_SUM_EQ; RING_OF_INT_SUB;
          RING_SUB_RDISTRIB; RING_OF_INT];
        ASM_SMT_TAC[RING_SUB_REFL; RING_SUM]];
      DISCH_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i < n` THENL
     [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&(q EXP e):int` THEN
      ASM_SMT_TAC[int_congruent; int_divides];
      MP_TAC(REWRITE_RULE[IN] (REWRITE_RULE[IN_ELIM_THM]
        (ISPECL [`{i:num | i < n}`; `x:num->int`] IN_EXTENSIONAL))) THEN
      MP_TAC(REWRITE_RULE[IN] (REWRITE_RULE[IN_ELIM_THM]
        (ISPECL [`{i:num | i < n}`; `y:num->int`] IN_EXTENSIONAL))) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x i. x IN group_carrier G /\ i < e
          ==> (enc:(num->int)->num->A) x i IN ring_carrier k /\
              ring_pow k (enc x i) (q EXP n) = enc x i`
  ASSUME_TAC THENL
   [EXPAND_TAC "enc" THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`] RING_ENDOMORPHISM_FROBENIUS_ITERATE)
      THEN
    ASM_REWRITE_TAC[ring_endomorphism] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`q:num`; `e:num`; `k:A ring`; `k:A ring`;
                   `\z:A. ring_pow k z (q EXP n)`]
      RH_MARGINAL_WITT_PACKING_MAP_HOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`W:(num->A) ring`; `W:(num->A) ring`;
      `rh_marginal_witt_packing_map e (\z:A. ring_pow k z (q EXP n))`;
      `{j:num | j < n}`; `x:num->int`;
      `\j. rh_marginal_witt_packing_teich q e k ((bb:num->A) j)`;
      `\j. rh_marginal_witt_packing_teich q e k ((bb:num->A) j)`]
     RH_MARGINAL_WITT_PACKING_HOM_SUM) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM;
                 RH_MARGINAL_WITT_PACKING_MAP_TEICH] THEN
    ABBREV_TAC
     `y = ring_sum W {j | j < n}
            (\j. ring_mul W (ring_of_int W ((x:num->int) j))
                   (rh_marginal_witt_packing_teich q e k ((bb:num->A) j)))` THEN
    DISCH_THEN(MP_TAC o C AP_THM `i:num`) THEN
    ASM_SMT_TAC[RH_MARGINAL_WITT_PACKING_COEFF_MAP; RING_SUM;
      rh_marginal_witt_packing_witt_carrier; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  EXISTS_TAC `grid:A->bool` THEN EXISTS_TAC `enc:(num->int)->num->A` THEN
  ASM_REWRITE_TAC[rh_marginal_witt_packing_grid] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`] RING_ENDOMORPHISM_FROBENIUS_ITERATE)
      THEN
    ASM_SMT_TAC[ring_endomorphism; RING_HOMOMORPHISM_SUB;
      INTEGRAL_DOMAIN_MUL_LCANCEL; FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB;
      RING_POW; RING_1; RING_MUL_RID; RING_SUB_EQ_0; ring_pow];
    ALL_TAC] THEN
  ABBREV_TAC
   `Tg = {z:num->A | z IN ring_carrier W /\
                     !i. i < e ==> z i IN ring_carrier k /\
                                   ring_pow k (z i) (q EXP n) = z i}` THEN
  SUBGOAL_THEN
   `group_carrier (G:(num->int) group) HAS_SIZE (q EXP e) EXP n /\
    (Tg:(num->A)->bool) HAS_SIZE (q EXP n) EXP e`
  MP_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "G" THEN
      REWRITE_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP;
                  RH_MARGINAL_WITT_PACKING_CARTESIAN_FUNSPACE] THEN
      ASM_SIMP_TAC[HAS_SIZE_FUNSPACE; HAS_SIZE_NUMSEG_LT; HAS_SIZE;
        FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING];
      SUBGOAL_THEN
       `Tg = {f:num->A | (!i. i IN {i | i < e} ==> f i IN grid) /\
                         (!i. ~(i IN {i | i < e}) ==> f i = ARB)}`
      SUBST1_TAC THENL
       [EXPAND_TAC "Tg" THEN
        REWRITE_TAC[GSYM(ASSUME `rh_marginal_witt_packing_witt_carrier e (k:A
          ring) = ring_carrier W`); rh_marginal_witt_packing_witt_carrier;
          RH_MARGINAL_WITT_PACKING_CARTESIAN_FUNSPACE; EXTENSION;
          IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
        ASM_SIMP_TAC[HAS_SIZE_FUNSPACE; HAS_SIZE_NUMSEG_LT; HAS_SIZE]]];
    REWRITE_TAC[HAS_SIZE; EXP_EXP] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`group_carrier (G:(num->int) group)`; `Tg:(num->A)->bool`;
                 `enc:(num->int)->num->A`] SURJECTIVE_IFF_INJECTIVE_GEN) THEN
  ASM_REWRITE_TAC[MULT_SYM; SUBSET; FORALL_IN_IMAGE] THEN
  EXPAND_TAC "Tg" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    ASM_SIMP_TAC[RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE];
    REWRITE_TAC[]]);;
