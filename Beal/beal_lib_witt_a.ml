(* ========================================================================= *)
(* Support file of Beal/beal_lib_witt.ml (which holds the definitions and    *)
(* the interface): the ring of ALL Witt vectors for every prime, 2           *)
(* included.                                                                 *)
(*                                                                           *)
(* rh_marginal_witt_packing_full p r (Tensor/rh_marginal_witt_packing.ml) is *)
(* the ring of the sequences x:num->C with values in r:C ring, with the Witt *)
(* polynomials of FLT as sum and product and the product with the            *)
(* vector -1 as negative; it is a ring for every prime p                     *)
(* (RH_MARGINAL_WITT_PACKING_FULL). FLT/wittring.ml has the theory of        *)
(* its ring witt_ring p r for odd p only; this file proves, for every prime, *)
(* what the truncated rings beal_witt p n r need. No constant is defined     *)
(* here; the statements are in terms of the full ring and of the ghost sums  *)
(* ring_sum r {i | i <= m} (\i. p^i x_i^(p^(m-i))).                          *)
(*                                                                           *)
(*   BEAL_WITT_FULL_TRUNC_RING    the sequences that vanish from n on, with  *)
(*                                the truncated operations of the full ring, *)
(*                                are a ring (the body of the definition of  *)
(*                                beal_witt p n r)                           *)
(*   BEAL_WITT_FULL_CARRIER       membership is slotwise                     *)
(*   BEAL_WITT_FULL_GHOST         every ghost component is a ring            *)
(*                                homomorphism to r                          *)
(*   BEAL_WITT_FULL_ADD_0         slot 0 of a sum                            *)
(*   BEAL_WITT_FULL_ADD_LOCAL, _MUL_LOCAL   slot j depends on the slots <= j *)
(*   BEAL_WITT_FULL_ADD_DISJOINT  vectors with disjoint supports add         *)
(*                                slotwise                                   *)
(*   BEAL_WITT_FULL_ADD_SHIFT     V x + V y = V (x + y) for the shift V      *)
(*   BEAL_WITT_FULL_STARTS_ADD    if x and y vanish below i, so does x + y,  *)
(*                                and its slot i is x i + y i                *)
(*   BEAL_WITT_FULL_SLOT_ADD_OF_STARTS   if y vanishes below i, slot i of    *)
(*                                x + y is x i + y i                         *)
(*   BEAL_WITT_FULL_TEICH_MUL_GHOST, _TEICH_MUL_SLOT   [a] x has the slots   *)
(*                                a^(p^j) x j                                *)
(*   BEAL_WITT_FULL_GHOST_DVD     p divides x_0^(p^m) - (ghost component m), *)
(*                                in any ring, for any p                     *)
(*   BEAL_WITT_FULL_KER_LATE      if p divides the slots below n and         *)
(*                                n <= m + 1, then p^n divides the ghost     *)
(*                                component m                                *)
(*                                                                           *)
(* Method: the identities of the Witt polynomials of FLT/wittvectors.ml      *)
(* and wittring.ml that hold for all primes (WITT_ADD_POLY_GHOST, _LOCAL,    *)
(* _0, _DISJOINT, _SHIFT, WITT_MUL_POLY_GHOST, _LOCAL, _0); for the          *)
(* Teichmuller product the ghost map over the integer polynomial ring        *)
(* (WITT_GHOST_INJECTIVE) and transport along the evaluation, as in          *)
(* RH_MARGINAL_WITT_PACKING_FULL_TEICH_MUL.                                  *)
(* Inputs: Tensor/rh_marginal_witt_packing.ml (not in the prelude).          *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Tensor/rh_marginal_witt_packing.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The truncated ring.                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_WITT_FULL_TRUNC_RING = prove
 (`!(p:num) (n:num) (r:C ring).
        prime p
        ==> ring_operations
             (ring({x:num->C | (!j. x j IN ring_carrier r) /\
                              (!j. n <= j ==> x j = ring_0 r)},
                  (\j:num. ring_0 r),
                  (\j:num. if j = 0 /\ ~(n = 0) then ring_1 r else ring_0 r),
                  (\(x:num->C) (j:num).
                       if j < n
                       then poly_extend (integer_ring,r) (ring_of_int r)
                              (\v. if FST v
                                   then rh_marginal_witt_packing_negone p r
                                          (SND v)
                                   else x(SND v))
                              (witt_mul_poly p j)
                       else ring_0 r),
                  (\(x:num->C) (y:num->C) (j:num).
                       if j < n
                       then poly_extend (integer_ring,r) (ring_of_int r)
                              (\v. if FST v then x(SND v) else y(SND v))
                              (witt_add_poly p j)
                       else ring_0 r),
                  (\(x:num->C) (y:num->C) (j:num).
                       if j < n
                       then poly_extend (integer_ring,r) (ring_of_int r)
                              (\v. if FST v then x(SND v) else y(SND v))
                              (witt_mul_poly p j)
                       else ring_0 r))) =
            ({x:num->C | (!j. x j IN ring_carrier r) /\
                           (!j. n <= j ==> x j = ring_0 r)},
               (\j:num. ring_0 r),
               (\j:num. if j = 0 /\ ~(n = 0) then ring_1 r else ring_0 r),
               (\(x:num->C) (j:num).
                    if j < n
                    then poly_extend (integer_ring,r) (ring_of_int r)
                           (\v. if FST v
                                then rh_marginal_witt_packing_negone p r
                                       (SND v)
                                else x(SND v))
                           (witt_mul_poly p j)
                    else ring_0 r),
               (\(x:num->C) (y:num->C) (j:num).
                    if j < n
                    then poly_extend (integer_ring,r) (ring_of_int r)
                           (\v. if FST v then x(SND v) else y(SND v))
                           (witt_add_poly p j)
                    else ring_0 r),
               (\(x:num->C) (y:num->C) (j:num).
                    if j < n
                    then poly_extend (integer_ring,r) (ring_of_int r)
                           (\v. if FST v then x(SND v) else y(SND v))
                           (witt_mul_poly p j)
                    else ring_0 r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num->C`,`:C`]
    RH_MARGINAL_WITT_PACKING_PUSHFORWARD) THEN
  EXISTS_TAC `rh_marginal_witt_packing_full p (r:C ring)` THEN
  EXISTS_TAC `\(x:num->C) (j:num). if j < n then x j else ring_0 r` THEN
  ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; RING_0];
    REWRITE_TAC[COND_ID];
    ASM_SMT_TAC[];
    REWRITE_TAC[IN_ELIM_THM; FUN_EQ_THM] THEN
    X_GEN_TAC `x:num->C` THEN DISCH_TAC THEN
    X_GEN_TAC `i:num` THEN ASM_CASES_TAC `(i:num) < n` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(BETA_RULE(ISPECL
     [`p:num`; `r:C ring`; `rh_marginal_witt_packing_negone p (r:C ring)`;
      `x:num->C`; `rh_marginal_witt_packing_negone p (r:C ring)`;
      `\j. if j < n then (x:num->C) j else ring_0 r`; `i:num`]
     WITT_MUL_POLY_LOCAL)) THEN
    ASM_SMT_TAC[RH_MARGINAL_WITT_PACKING_NEGONE_IN];
    ALL_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; FUN_EQ_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN ASM_CASES_TAC `(i:num) < n` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MAP_EVERY (fun th -> MP_TAC(BETA_RULE(ISPECL
     [`p:num`; `r:C ring`; `x:num->C`; `y:num->C`;
      `\j. if j < n then (x:num->C) j else ring_0 r`;
      `\j. if j < n then (y:num->C) j else ring_0 r`; `i:num`] th)))
   [WITT_ADD_POLY_LOCAL; WITT_MUL_POLY_LOCAL] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Slots of sums and products; ghost components.                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_WITT_FULL_CARRIER = prove
 (`!(p:num) (r:C ring) x.
        prime p
        ==> (x IN ring_carrier(rh_marginal_witt_packing_full p r) <=>
             !i. x i IN ring_carrier r)`,
  SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL; IN_ELIM_THM]);;

let BEAL_WITT_FULL_GHOST = prove
 (`!(p:num) (r:C ring) (m:num).
        prime p
        ==> ring_homomorphism(rh_marginal_witt_packing_full p r,r)
              (\x. ring_sum r {i | i <= m}
                    (\i. ring_mul r (ring_of_num r (p EXP i))
                           (ring_pow r (x i) (p EXP (m - i)))))`,
  ASM_SIMP_TAC[RING_HOMOMORPHISM; RH_MARGINAL_WITT_PACKING_FULL; SUBSET;
    FORALL_IN_IMAGE; IN_ELIM_THM; RING_SUM; WITT_GHOST_TEICHMULLER; PRIME_IMP_NZ;
    RING_1; RING_POW_ONE; WITT_ADD_POLY_GHOST; WITT_MUL_POLY_GHOST]);;

let BEAL_WITT_FULL_ADD_0 = prove
 (`!(p:num) (r:C ring) x y.
        prime p /\ (!j. x j IN ring_carrier r) /\ (!j. y j IN ring_carrier r)
        ==> ring_add (rh_marginal_witt_packing_full p r) x y 0 =
            ring_add r (x 0) (y 0)`,
  ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL; WITT_ADD_POLY_0]);;

let BEAL_WITT_FULL_ADD_DISJOINT = prove
 (`!(p:num) (r:C ring) x y.
        prime p /\ (!j. x j IN ring_carrier r) /\ (!j. y j IN ring_carrier r) /\
        (!j. x j = ring_0 r \/ y j = ring_0 r)
        ==> ring_add (rh_marginal_witt_packing_full p r) x y =
            (\i. ring_add r (x i) (y i))`,
  ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL; WITT_ADD_POLY_DISJOINT]);;

let BEAL_WITT_FULL_ADD_SHIFT = prove
 (`!(p:num) (r:C ring) x y.
        prime p /\ (!j. x j IN ring_carrier r) /\ (!j. y j IN ring_carrier r)
        ==> ring_add (rh_marginal_witt_packing_full p r)
              (\i. if i = 0 then ring_0 r else x(i - 1))
              (\i. if i = 0 then ring_0 r else y(i - 1)) =
            (\i. if i = 0 then ring_0 r
                 else ring_add (rh_marginal_witt_packing_full p r) x y (i - 1))`,
  ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL; WITT_ADD_POLY_SHIFT]);;

let BEAL_WITT_FULL_STARTS_ADD = prove
 (`!(p:num) (r:C ring) (i:num) x y.
        prime p /\ (!j. x j IN ring_carrier r) /\ (!j. y j IN ring_carrier r) /\
        (!j. j < i ==> x j = ring_0 r) /\ (!j. j < i ==> y j = ring_0 r)
        ==> (!j. j < i
                 ==> ring_add (rh_marginal_witt_packing_full p r) x y j =
                     ring_0 r) /\
            ring_add (rh_marginal_witt_packing_full p r) x y i =
            ring_add r (x i) (y i)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[BEAL_WITT_FULL_ADD_0];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `x = (\k. if k = 0 then ring_0 r else (\k. (x:num->C) (SUC k)) (k - 1)) /\
    y = (\k. if k = 0 then ring_0 r else (\k. (y:num->C) (SUC k)) (k - 1))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `r:C ring`; `\k. (x:num->C) (SUC k)`;
                 `\k. (y:num->C) (SUC k)`] BEAL_WITT_FULL_ADD_SHIFT) THEN
  ASM_SMT_TAC[]);;

let BEAL_WITT_FULL_ADD_LOCAL = prove
 (`!(p:num) (r:C ring) x y x' y' (j:num).
        prime p /\
        (!k. k <= j ==> x k IN ring_carrier r /\ y k IN ring_carrier r /\
                        x' k = x k /\ y' k = y k)
        ==> ring_add (rh_marginal_witt_packing_full p r) x' y' j =
            ring_add (rh_marginal_witt_packing_full p r) x y j`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL] THEN
  MATCH_MP_TAC WITT_ADD_POLY_LOCAL THEN ASM_REWRITE_TAC[]);;

let BEAL_WITT_FULL_MUL_LOCAL = prove
 (`!(p:num) (r:C ring) x y x' y' (j:num).
        prime p /\
        (!k. k <= j ==> x k IN ring_carrier r /\ y k IN ring_carrier r /\
                        x' k = x k /\ y' k = y k)
        ==> ring_mul (rh_marginal_witt_packing_full p r) x' y' j =
            ring_mul (rh_marginal_witt_packing_full p r) x y j`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL] THEN
  MATCH_MP_TAC WITT_MUL_POLY_LOCAL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Addition when the early slots vanish; the Teichmuller product.            *)
(* ------------------------------------------------------------------------- *)

let BEAL_WITT_FULL_SLOT_ADD_OF_STARTS = prove
 (`!(p:num) (r:C ring) x y (i:num).
        prime p /\ (!j. x j IN ring_carrier r) /\ (!j. y j IN ring_carrier r) /\
        (!j. j < i ==> y j = ring_0 r)
        ==> ring_add (rh_marginal_witt_packing_full p r) x y i =
            ring_add r (x i) (y i)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `fr = rh_marginal_witt_packing_full p (r:C ring)` THEN
  ABBREV_TAC `a = \j:num. if j < i then (x:num->C) j else ring_0 r` THEN
  ABBREV_TAC `b = \j:num. if j < i then ring_0 r else (x:num->C) j` THEN
  SUBGOAL_THEN
   `(!j. (a:num->C) j IN ring_carrier r) /\
    (!j. (b:num->C) j IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:num->C) IN ring_carrier fr /\ b IN ring_carrier fr /\
    x IN ring_carrier fr /\ y IN ring_carrier fr`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "fr" THEN ASM_SIMP_TAC[BEAL_WITT_FULL_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_add fr (a:num->C) b = x` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WITT_FULL_ADD_DISJOINT; FUN_EQ_THM; RING_ADD_RZERO;
     RING_ADD_LZERO];
    ALL_TAC] THEN
  ABBREV_TAC `z:num->C = ring_add fr b y` THEN
  SUBGOAL_THEN `(z:num->C) IN ring_carrier fr` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. (z:num->C) j IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WITT_FULL_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add fr (x:num->C) y = ring_add fr a z` SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_ADD_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `r:C ring`; `i:num`; `b:num->C`; `y:num->C`]
    BEAL_WITT_FULL_STARTS_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "b" THEN SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `r:C ring`; `a:num->C`; `z:num->C`]
    BEAL_WITT_FULL_ADD_DISJOINT) THEN
  ASM_SMT_TAC[RING_ADD_LZERO]);;

let BEAL_WITT_FULL_TEICH_MUL_GHOST = prove
 (`!(p:num) (r:C ring) a x (k:num).
        a IN ring_carrier r /\ (!i. x i IN ring_carrier r)
        ==> ring_sum r {i | i <= k}
              (\i. ring_mul r (ring_of_num r (p EXP i))
                     (ring_pow r (ring_mul r (ring_pow r a (p EXP i)) (x i))
                                 (p EXP (k - i)))) =
            ring_mul r (ring_pow r a (p EXP k))
             (ring_sum r {i | i <= k}
               (\i. ring_mul r (ring_of_num r (p EXP i))
                      (ring_pow r (x i) (p EXP (k - i)))))`,
  MATCH_ACCEPT_TAC WITT_TEICHMULLER_MUL_COEFF_GHOST);;

let BEAL_WITT_FULL_TEICH_MUL_SLOT = prove
 (`!(p:num) (r:C ring) a x.
        prime p /\ a IN ring_carrier r /\ (!i. x i IN ring_carrier r)
        ==> ring_mul (rh_marginal_witt_packing_full p r)
              (\i. if i = 0 then a else ring_0 r) x =
            (\j. ring_mul r (ring_pow r a (p EXP j)) (x j))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL] THEN
  ABBREV_TAC `U = poly_ring integer_ring (:C)` THEN
  ABBREV_TAC
   `ev = poly_extend (integer_ring,r) (ring_of_int r)
           (\a:C. if a IN ring_carrier r then a else ring_0 r)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(U:((C->num)->int) ring,r:C ring)
                     (ev:((C->num)->int)->C)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND;
     RING_HOMOMORPHISM_INTEGER_RING_OF_INT; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:C. a IN ring_carrier r
          ==> poly_var integer_ring a IN ring_carrier U /\
              ev(poly_var integer_ring a:(C->num)->int) = a`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_VAR_UNIV; POLY_EXTEND_VAR;
     RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  ABBREV_TAC `A = poly_var integer_ring (a:C):(C->num)->int` THEN
  ABBREV_TAC
   `X = \i:num. poly_var integer_ring ((x:num->C) i):(C->num)->int` THEN
  SUBGOAL_THEN
   `(A:(C->num)->int) IN ring_carrier U /\
    (ev:((C->num)->int)->C) A = a /\
    (!i. (X:num->(C->num)->int) i IN ring_carrier U) /\
    (!i. ev (X i) = (x:num->C) i)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "X"] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. poly_extend (integer_ring,U) (ring_of_int U)
          (\v. if FST v then (if SND v = 0 then A else ring_0 U)
               else (X:num->(C->num)->int) (SND v))
          (witt_mul_poly p j) =
        ring_mul U (ring_pow U A (p EXP j)) (X j)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `integral_domain(U:((C->num)->int) ring) /\ ring_char U = 0`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[INTEGRAL_DOMAIN_POLY_RING; INTEGRAL_DOMAIN_INTEGER_RING;
       RING_CHAR_POLY_RING; INTEGER_RING_CHAR];
      ALL_TAC] THEN
    MATCH_MP_TAC WITT_GHOST_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`U:((C->num)->int) ring`; `p:num`] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; POLY_EXTEND; RING_MUL; RING_POW] THEN
    X_GEN_TAC `k:num` THEN
    MP_TAC(ISPECL [`p:num`; `U:((C->num)->int) ring`;
                   `\i. if i = 0 then A else ring_0 U:(C->num)->int`;
                   `X:num->(C->num)->int`; `k:num`]
      WITT_MUL_POLY_GHOST) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[WITT_GHOST_TEICHMULLER; PRIME_IMP_NZ;
                 BEAL_WITT_FULL_TEICH_MUL_GHOST];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `ev:((C->num)->int)->C` o SPEC `j:num`) THEN
  MP_TAC(ISPECL [`p:num`; `U:((C->num)->int) ring`; `r:C ring`;
                 `ev:((C->num)->int)->C`;
                 `\i. if i = 0 then A else ring_0 U:(C->num)->int`;
                 `X:num->(C->num)->int`; `j:num`]
    WITT_MUL_POLY_HOMOMORPHIC_IMAGE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(MESON[] `(a:C) = b /\ (c:C) = d ==> a = c ==> b = d`) THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    REPEAT(COND_CASES_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_0]);
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW])]);;

(* ------------------------------------------------------------------------- *)
(* Divisibility of ghost components.                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_WITT_FULL_GHOST_DVD = prove
 (`!(p:num) (r:C ring) (m:num) x.
        (!i. x i IN ring_carrier r)
        ==> ring_divides r (ring_of_num r p)
              (ring_sub r (ring_pow r (x 0) (p EXP m))
                 (ring_sum r {i | i <= m}
                    (\i. ring_mul r (ring_of_num r (p EXP i))
                           (ring_pow r (x i) (p EXP (m - i))))))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN X_GEN_TAC `x:num->C` THEN
  DISCH_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `i <= 0 <=> i = 0`; SING_GSPEC; RING_SUM_SING;
                 SUB_REFL; EXP; RING_OF_NUM_1; RING_MUL_LID; RING_POW;
                   RING_SUB_REFL; RING_DIVIDES_0;
                 RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[WITT_GHOST_SUC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\i:num. ring_pow r ((x:num->C) i) p`) THEN
  ASM_SIMP_TAC[RING_POW; RING_POW_POW; EXP; RING_OF_NUM_MUL] THEN
  ABBREV_TAC
   `G = ring_sum r {i | i <= m}
          (\i. ring_mul r (ring_of_num r (p EXP i))
                 (ring_pow r ((x:num->C) i) (p * p EXP (m - i))))` THEN
  DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (RING_RULE
   `!r a g t:C. a IN ring_carrier r /\ g IN ring_carrier r /\
                t IN ring_carrier r
                ==> ring_sub r a (ring_add r g t) =
                    ring_sub r (ring_sub r a g) t`) o rand o snd) THEN
  ASM_SMT_TAC[RING_POW; RING_MUL; RING_OF_NUM; RING_DIVIDES_SUB;
    RING_DIVIDES_RMUL; RING_DIVIDES_REFL; RING_SUM]);;

let BEAL_WITT_FULL_KER_LATE = prove
 (`!(p:num) (n:num) (m:num) (r:C ring) x.
        prime p /\ n <= m + 1 /\ (!i. x i IN ring_carrier r) /\
        (!i. i < n ==> ring_divides r (ring_of_num r p) (x i))
        ==> ring_divides r (ring_of_num r (p EXP n))
              (ring_sum r {i | i <= m}
                 (\i. ring_mul r (ring_of_num r (p EXP i))
                        (ring_pow r (x i) (p EXP (m - i)))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_DIVIDES_SUM THEN
  REWRITE_TAC[RING_OF_NUM; IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN
  DISCH_TAC THEN REWRITE_TAC[RING_OF_NUM_EXP] THEN
  ASM_CASES_TAC `(i:num) < n` THENL
   [TRANS_TAC RING_DIVIDES_TRANS `ring_mul r (ring_pow r (ring_of_num r p) i)
      (ring_pow r (ring_of_num (r:C ring) p) (p EXP (m - i)))` THEN
    CONJ_TAC THENL
     [SIMP_TAC[GSYM RING_POW_ADD; RING_OF_NUM] THEN
      MATCH_MP_TAC RING_DIVIDES_POW_LE THEN REWRITE_TAC[RING_OF_NUM] THEN
      MP_TAC(SPEC `m - i:num` LT_POW2_REFL) THEN
      MP_TAC(SPECL [`2`; `p:num`; `m - i:num`] EXP_MONO_LE_IMP) THEN
      ASM_SMT_TAC[PRIME_GE_2];
      MATCH_MP_TAC RING_DIVIDES_LMUL2 THEN SIMP_TAC[RING_POW; RING_OF_NUM] THEN
      MATCH_MP_TAC RING_DIVIDES_POW_POW THEN ASM_SIMP_TAC[]];
    ASM_SMT_TAC[RING_DIVIDES_RMUL; RING_POW; RING_DIVIDES_POW_LE;
      RING_OF_NUM]]);;

type_invention_error := false;;
