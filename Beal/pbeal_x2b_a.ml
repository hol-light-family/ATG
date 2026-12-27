(* ========================================================================= *)
(* The index of a lattice of rank two given by local frames.                 *)
(*                                                                           *)
(* Source: HEIGHT, Section 8.2 (the covolume by local indices).              *)
(*                                                                           *)
(* pbeal_x2_in k P d1 d2 z: z lies in the lattice O_P d1 + O_P d2 at the     *)
(* finite place P, written without division: |det(z,d2)|_P <= |det(d1,d2)|_P *)
(* and |det(d1,z)|_P <= |det(d1,d2)|_P.                                      *)
(*                                                                           *)
(* PBEAL_X2B_INDEX: for a finite set s of finite places and integral frames  *)
(* d1 P, d2 P (P in s) with nonzero determinants delta_P there is a finite   *)
(* set R in O^2, with at most prod_P |delta_P|_P^(-e_P f_P) = prod_P         *)
(* N(P)^(v_P(delta_P)) elements, that meets every class of O^2 modulo the    *)
(* lattice of the z in O^2 with pbeal_x2_in k P (d1 P) (d2 P) z for all P in *)
(* s.                                                                        *)
(*                                                                           *)
(* The frames are arbitrary integral frames (a frame of unit determinant at  *)
(* P cannot always be made integral with determinant outside P by scaling    *)
(* its two vectors: b1 = (1,0), b2 = (1/pi,1)), and only the upper bound for *)
(* the number of classes is stated (it is all that is used; equality         *)
(* holds).                                                                   *)
(*                                                                           *)
(* Proof (no elementary divisors). At each P let m be the second coordinate  *)
(* of d1 P or d2 P of larger absolute value; r2 = |m|_P, r1 = |delta_P|_P/r2 *)
(* (PBEAL_X2B_LOCAL_SEL, PBEAL_X2B_LOCAL). Then (a,0) is in the local        *)
(* lattice if |a|_P <= r1, and every b with |b|_P <= r2 has a local lift     *)
(* (l,b) with l integral at P. Strong approximation                          *)
(* (TR_ARITH_FIN_PLACE_STRONG_APPROX) glues the local lifts to l in O        *)
(* (PBEAL_X2B_LIFT). With T1, T2 sets of representatives of O modulo the     *)
(* ideal of the a with |a|_P <= r1 P and modulo the ideal of the b with      *)
(* |b|_P <= r2 P (PBEAL_X2B_RADIUS_REPS: at most prod r^(-e_P f_P) elements, *)
(* by the norm of a product of prime powers), R = T1 x T2 (PBEAL_X2B_INDEX). *)
(* Of general use: PBEAL_X2B_ABV (the absolute value at a finite place on    *)
(* products, sums, differences, quotients; positivity; integers),            *)
(* PBEAL_X2B_TRANSVERSAL, PBEAL_X2B_PRIME_POWER_IDEAL,                       *)
(* PBEAL_X2B_RADIUS_REPS, PBEAL_X2B_IN_ADD, PBEAL_X2B_IN_MUL.                *)
(*                                                                           *)
(* Inputs: Beal/pbeal_x2r_a.ml, Tensor/tr_arith_place_value.ml,              *)
(* Tensor/tr_arith_place_approx.ml, ANT/dedekind.ml                          *)
(* (DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS), ANT/ideal_norm.ml                  *)
(* (DEDEKIND_IDEAL_NORM_PRIME_POWERS).                                       *)
(* Used in Beal/pbeal_x2b.ml.                                                *)
(*                                                                           *)
(* Overload priority: prioritize_real, then prioritize_num (numerals are     *)
(* natural numbers unless the context forces reals).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 16 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_x2r_a.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Representatives of O modulo an ideal; the ideal with given exponents at   *)
(* finitely many primes; representatives for given radii.                    *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2B_TRANSVERSAL = prove
 (`!(k:A ring) j.
        number_field k /\ ring_ideal (ring_of_integers k) j /\
        ~(j = {ring_0 k})
        ==> ?T0. FINITE T0 /\ T0 SUBSET ring_carrier(ring_of_integers k) /\
                 CARD T0 <= ideal_norm (ring_of_integers k) j /\
                 !x. x IN ring_carrier(ring_of_integers k)
                     ==> ?t. t IN T0 /\ ring_sub k x t IN j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FINITE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `rep = \c:A->bool. @x:A. x IN ring_carrier(ring_of_integers k) /\
                            ring_coset (ring_of_integers k) j x = c` THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier(ring_of_integers k)
          ==> rep(ring_coset (ring_of_integers k) j x) IN
              ring_carrier(ring_of_integers k) /\
              ring_coset (ring_of_integers k) j
                (rep(ring_coset (ring_of_integers k) j x)) =
              ring_coset (ring_of_integers k) j x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE (rep:(A->bool)->A)
          (ring_carrier(quotient_ring (ring_of_integers k) j))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING; SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC];
    ASM_SIMP_TAC[ideal_norm; CARD_IMAGE_LE];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXISTS_TAC
     `(rep:(A->bool)->A)(ring_coset (ring_of_integers k) j x)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING; IN_IMAGE] THEN
      EXISTS_TAC `ring_coset (ring_of_integers k) j (x:A)` THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[RING_COSET_EQ; RING_OF_INTEGERS]]]);;

let PBEAL_X2B_PRIME_POWER_IDEAL = prove
 (`!(k:A ring) t (e:(A->bool)->num).
        number_field k /\ FINITE t /\ t SUBSET tr_arith_fin_place k
        ==> ?j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                &(ideal_norm (ring_of_integers k) j) =
                product t (\P. &(ideal_norm (ring_of_integers k) P) pow e P) /\
                !x. x IN j <=>
                    x IN ring_carrier(ring_of_integers k) /\
                    !P. P IN t ==> x IN ideal_pow (ring_of_integers k) P (e P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN (t:(A->bool)->bool)
        ==> prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
            FINITE(ring_carrier(quotient_ring (ring_of_integers k) P)) /\
            P IN tr_arith_fin_place k`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(P:A->bool) IN tr_arith_fin_place k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_FINITE_QUOTIENT] THEN
    UNDISCH_TAC `(P:A->bool) IN tr_arith_fin_place k` THEN
    SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM];
    ALL_TAC] THEN
  EXISTS_TAC `ideal_product (ring_of_integers k) t
                (\P. ideal_pow (ring_of_integers k) P
                     ((e:(A->bool)->num) P))` THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `t:(A->bool)->bool`;
                 `e:(A->bool)->num`] DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
    DEDEKIND_IDEAL_NORM_PRIME_POWERS; REAL_OF_NUM_NPRODUCT; REAL_OF_NUM_POW;
    DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS_INTERS; IN_INTER; INTERS_GSPEC;
    IN_ELIM_THM]);;

let PBEAL_X2B_RADIUS_REPS = prove
 (`!(k:A ring) s (r:(A->bool)->real).
        number_field k /\ FINITE s /\ s SUBSET tr_arith_fin_place k /\
        (!P. P IN s
             ==> ?y. y IN ring_carrier k /\ ~(y = ring_0 k) /\
                     tr_arith_fin_place_abv k P y <= &1 /\
                     tr_arith_fin_place_abv k P y = r P)
        ==> ?T0. FINITE T0 /\ T0 SUBSET ring_carrier(ring_of_integers k) /\
                 &(CARD T0) <=
                 product s (\P. inv(r P pow tr_arith_fin_place_deg k P)) /\
                 !x. x IN ring_carrier(ring_of_integers k)
                     ==> ?t. t IN T0 /\
                             !P. P IN s
                                 ==> tr_arith_fin_place_abv k P
                                       (ring_sub k x t) <= r P`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?e. !P. P IN s
            ==> (r:(A->bool)->real) P =
                tr_arith_fin_place_step (k:A ring) P zpow --(&(e P))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[TR_ARITH_FIN_PLACE_EXISTS_STEP_EXP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `e:(A->bool)->num`]
    PBEAL_X2B_PRIME_POWER_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "norm")
     ASSUME_TAC)))) THEN
  MP_TAC(SPEC_ALL PBEAL_X2B_TRANSVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `T0:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&(ideal_norm (ring_of_integers k) (j:A->bool))` THEN
    (CONJ_TAC THENL
      [REWRITE_TAC[REAL_OF_NUM_LE] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    USE_THEN "norm" SUBST1_TAC THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN ASM_SMT_TAC[PRODUCT_EQ;
      TR_ARITH_FIN_PLACE_STEP_POW_DEG; REAL_ZPOW_NEG; REAL_ZPOW_NUM; REAL_POW_INV;
      REAL_POW_POW];
    ASM_SMT_TAC[TR_ARITH_FIN_PLACE_MEM_POW_IFF]]);;

(* ------------------------------------------------------------------------- *)
(* The absolute value at a finite place; determinant identities.             *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2B_ABV = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> tr_arith_fin_place_abv k P (ring_mul k x y) =
                       tr_arith_fin_place_abv k P x *
                       tr_arith_fin_place_abv k P y) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> tr_arith_fin_place_abv k P (ring_add k x y) <=
                       max (tr_arith_fin_place_abv k P x)
                           (tr_arith_fin_place_abv k P y)) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> tr_arith_fin_place_abv k P (ring_sub k x y) <=
                       max (tr_arith_fin_place_abv k P x)
                           (tr_arith_fin_place_abv k P y)) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> tr_arith_fin_place_abv k P (ring_div k x y) =
                       tr_arith_fin_place_abv k P x /
                       tr_arith_fin_place_abv k P y) /\
            (!x. x IN ring_carrier k
                 ==> &0 <= tr_arith_fin_place_abv k P x /\
                     tr_arith_fin_place_abv k P (ring_neg k x) =
                     tr_arith_fin_place_abv k P x /\
                     (tr_arith_fin_place_abv k P x = &0 <=> x = ring_0 k) /\
                     (&0 < tr_arith_fin_place_abv k P x <=> ~(x = ring_0 k))) /\
            (!x. x IN ring_carrier(ring_of_integers k)
                 ==> tr_arith_fin_place_abv k P x <= &1) /\
            tr_arith_fin_place_abv k P (ring_0 k) = &0 /\
            tr_arith_fin_place_abv k P (ring_1 k) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_IS_NONARCHIMEDEAN) THEN
  ASM_REWRITE_TAC[nonarchimedean_absolute_value] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k
          ==> tr_arith_fin_place_abv k P (ring_neg k x) =
              tr_arith_fin_place_abv k P x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_NEG];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_LE_ONE; TR_ARITH_FIN_PLACE_ABV_0; ring_sub;
    RING_NEG; ABSOLUTE_VALUE_DIV; ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL]);;

let PBEAL_X2B_DET_ID = prove
 (`!(r:A ring) a t x1 x2 y1 y2 z1 z2 e1 m.
        a IN ring_carrier r /\ t IN ring_carrier r /\
        x1 IN ring_carrier r /\ x2 IN ring_carrier r /\
        y1 IN ring_carrier r /\ y2 IN ring_carrier r /\
        z1 IN ring_carrier r /\ z2 IN ring_carrier r /\
        e1 IN ring_carrier r /\ m IN ring_carrier r
        ==> ring_sub r (ring_mul r a y2) (ring_mul r (ring_0 r) y1) =
            ring_mul r a y2 /\
            ring_sub r (ring_mul r x1 (ring_0 r)) (ring_mul r x2 a) =
            ring_neg r (ring_mul r x2 a) /\
            ring_sub r (ring_mul r (ring_mul r t e1) y2)
                       (ring_mul r (ring_mul r t m) y1) =
            ring_mul r t (ring_sub r (ring_mul r e1 y2) (ring_mul r m y1)) /\
            ring_sub r (ring_mul r x1 (ring_mul r t m))
                       (ring_mul r x2 (ring_mul r t e1)) =
            ring_mul r t (ring_sub r (ring_mul r x1 m) (ring_mul r x2 e1)) /\
            ring_sub r (ring_mul r (ring_add r x1 z1) y2)
                       (ring_mul r (ring_add r x2 z2) y1) =
            ring_add r (ring_sub r (ring_mul r x1 y2) (ring_mul r x2 y1))
                       (ring_sub r (ring_mul r z1 y2) (ring_mul r z2 y1)) /\
            ring_sub r (ring_mul r y1 (ring_add r x2 z2))
                       (ring_mul r y2 (ring_add r x1 z1)) =
            ring_add r (ring_sub r (ring_mul r y1 x2) (ring_mul r y2 x1))
                       (ring_sub r (ring_mul r y1 z2) (ring_mul r y2 z1)) /\
            ring_sub r (ring_mul r x1 x2) (ring_mul r x2 x1) = ring_0 r`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let PBEAL_X2B_DIV_MUL = prove
 (`!(f:A ring) a b.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f)
        ==> ring_mul f (ring_div f a b) b = a`,
  FIELD_TAC);;

let PBEAL_X2B_LOCAL_SEL = prove
 (`!(k:A ring) P (d1:A#A) (d2:A#A) (e:A#A).
        number_field k /\ P IN tr_arith_fin_place k /\
        FST d1 IN ring_carrier(ring_of_integers k) /\
        SND d1 IN ring_carrier(ring_of_integers k) /\
        FST d2 IN ring_carrier(ring_of_integers k) /\
        SND d2 IN ring_carrier(ring_of_integers k) /\
        FST e IN ring_carrier(ring_of_integers k) /\
        SND e IN ring_carrier(ring_of_integers k) /\
        ~(pbeal_x2_det k d1 d2 = ring_0 k) /\
        tr_arith_fin_place_abv k P (SND d1) <=
        tr_arith_fin_place_abv k P (SND e) /\
        tr_arith_fin_place_abv k P (SND d2) <=
        tr_arith_fin_place_abv k P (SND e) /\
        tr_arith_fin_place_abv k P (pbeal_x2_det k e d2) <=
        tr_arith_fin_place_abv k P (pbeal_x2_det k d1 d2) /\
        tr_arith_fin_place_abv k P (pbeal_x2_det k d1 e) <=
        tr_arith_fin_place_abv k P (pbeal_x2_det k d1 d2) /\
        tr_arith_fin_place_abv k P (pbeal_x2_det k d1 d2) <=
        tr_arith_fin_place_abv k P (SND e)
        ==> ?r1 r2.
              (?y. y IN ring_carrier k /\ ~(y = ring_0 k) /\
                   tr_arith_fin_place_abv k P y <= &1 /\
                   tr_arith_fin_place_abv k P y = r1) /\
              (?y. y IN ring_carrier k /\ ~(y = ring_0 k) /\
                   tr_arith_fin_place_abv k P y <= &1 /\
                   tr_arith_fin_place_abv k P y = r2) /\
              r1 * r2 = tr_arith_fin_place_abv k P (pbeal_x2_det k d1 d2) /\
              (!a. a IN ring_carrier k /\ tr_arith_fin_place_abv k P a <= r1
                   ==> tr_arith_fin_place_abv k P
                         (pbeal_x2_det k (a,ring_0 k) d2) <=
                       tr_arith_fin_place_abv k P (pbeal_x2_det k d1 d2) /\
                       tr_arith_fin_place_abv k P
                         (pbeal_x2_det k d1 (a,ring_0 k)) <=
                       tr_arith_fin_place_abv k P (pbeal_x2_det k d1 d2)) /\
              (!b. b IN ring_carrier k /\ tr_arith_fin_place_abv k P b <= r2
                   ==> ?l. l IN ring_carrier k /\
                           tr_arith_fin_place_abv k P l <= &1 /\
                           tr_arith_fin_place_abv k P
                             (pbeal_x2_det k (l,b) d2) <=
                           tr_arith_fin_place_abv k P (pbeal_x2_det k d1 d2) /\
                           tr_arith_fin_place_abv k P
                             (pbeal_x2_det k d1 (l,b)) <=
                           tr_arith_fin_place_abv k P (pbeal_x2_det k d1 d2))`,
  REWRITE_TAC[FORALL_PAIR_THM; pbeal_x2_det] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `P:A->bool`; `d11:A`; `d12:A`; `d21:A`; `d22:A`;
    `e1:A`; `m:A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  STRIP_ASSUME_TAC(SPEC_ALL PBEAL_X2R_OINT) THEN
  MP_TAC(SPEC_ALL PBEAL_X2B_ABV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(d11:A) IN ring_carrier k /\ d12 IN ring_carrier k /\
    d21 IN ring_carrier k /\ d22 IN ring_carrier k /\
    e1 IN ring_carrier k /\ m IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_mul k d11 d22) (ring_mul k d12 d21):A IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `dl:A = ring_sub k (ring_mul k d11 d22) (ring_mul k d12 d21)` THEN
  SUBGOAL_THEN `~(m:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k
          ==> tr_arith_fin_place_abv k P (ring_div k a m) =
              tr_arith_fin_place_abv k P a / tr_arith_fin_place_abv k P m /\
              ring_div k a m IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  EXISTS_TAC `tr_arith_fin_place_abv k P (ring_div k (dl:A) m)` THEN
  EXISTS_TAC `tr_arith_fin_place_abv k P (m:A)` THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `ring_div k (dl:A) m` THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_0; REAL_LE_LDIV_EQ; REAL_MUL_LID];
    EXISTS_TAC `m:A` THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[REAL_DIV_RMUL];
    X_GEN_TAC `a:A` THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[PBEAL_X2B_DET_ID; RING_MUL] THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `tr_arith_fin_place_abv k P (a:A) *
        tr_arith_fin_place_abv k P (m:A)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[];
      TRANS_TAC REAL_LE_TRANS `tr_arith_fin_place_abv k P (a:A) *
        tr_arith_fin_place_abv k P (m:A)` THEN
      ASM_SMT_TAC[REAL_LE_LMUL]];
    X_GEN_TAC `b:A` THEN STRIP_TAC THEN
    EXISTS_TAC `ring_mul k (ring_div k (b:A) m) e1` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `b:A`; `ring_div k (b:A) m`; `d11:A`; `d12:A`; `d21:A`;
      `d22:A`; `b:A`; `b:A`; `e1:A`; `m:A`] PBEAL_X2B_DET_ID) THEN
    ASM_SIMP_TAC[PBEAL_X2B_DIV_MUL] THEN
    DISCH_THEN(fun th -> REWRITE_TAC
     []) THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
    (REPEAT CONJ_TAC THEN
     GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
     MATCH_MP_TAC REAL_LE_MUL2 THEN
     ASM_SIMP_TAC[RING_MUL; RING_SUB; REAL_LE_DIV; REAL_LE_LDIV_EQ;
                  REAL_MUL_LID])]);;

(* ------------------------------------------------------------------------- *)
(* The local lattice O_P d1 + O_P d2 (pbeal_x2_in) and its two radii.        *)
(* ------------------------------------------------------------------------- *)

let pbeal_x2_in = new_definition
 `pbeal_x2_in (k:A ring) (P:A->bool) (d1:A#A) (d2:A#A) (z:A#A) <=>
        tr_arith_fin_place_abv k P (pbeal_x2_det k z d2) <=
        tr_arith_fin_place_abv k P (pbeal_x2_det k d1 d2) /\
        tr_arith_fin_place_abv k P (pbeal_x2_det k d1 z) <=
        tr_arith_fin_place_abv k P (pbeal_x2_det k d1 d2)`;;

let PBEAL_X2B_REAL1 = prove
 (`!a b c d m. &0 <= a /\ a <= &1 /\ &0 <= d /\ d <= &1 /\
               &0 <= b /\ &0 <= c /\ b <= m /\ c <= m
               ==> max (a * b) (c * d) <= m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_MAX_LE] THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]]);;

let PBEAL_X2B_LOCAL = prove
 (`!(k:A ring) P (d1:A#A) (d2:A#A).
        number_field k /\ P IN tr_arith_fin_place k /\
        FST d1 IN ring_carrier(ring_of_integers k) /\
        SND d1 IN ring_carrier(ring_of_integers k) /\
        FST d2 IN ring_carrier(ring_of_integers k) /\
        SND d2 IN ring_carrier(ring_of_integers k) /\
        ~(pbeal_x2_det k d1 d2 = ring_0 k)
        ==> ?r1 r2.
              (?y. y IN ring_carrier k /\ ~(y = ring_0 k) /\
                   tr_arith_fin_place_abv k P y <= &1 /\
                   tr_arith_fin_place_abv k P y = r1) /\
              (?y. y IN ring_carrier k /\ ~(y = ring_0 k) /\
                   tr_arith_fin_place_abv k P y <= &1 /\
                   tr_arith_fin_place_abv k P y = r2) /\
              r1 * r2 = tr_arith_fin_place_abv k P (pbeal_x2_det k d1 d2) /\
              (!a. a IN ring_carrier k /\ tr_arith_fin_place_abv k P a <= r1
                   ==> pbeal_x2_in k P d1 d2 (a,ring_0 k)) /\
              (!b. b IN ring_carrier k /\ tr_arith_fin_place_abv k P b <= r2
                   ==> ?l. l IN ring_carrier k /\
                           tr_arith_fin_place_abv k P l <= &1 /\
                           pbeal_x2_in k P d1 d2 (l,b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[pbeal_x2_in] THEN
  STRIP_ASSUME_TAC(SPEC_ALL PBEAL_X2R_OINT) THEN
  MP_TAC(SPEC_ALL PBEAL_X2B_ABV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FST(d1:A#A) IN ring_carrier k /\ SND d1 IN ring_carrier k /\
    FST(d2:A#A) IN ring_carrier k /\ SND d2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:A. m IN ring_carrier k /\
          tr_arith_fin_place_abv k P (SND(d1:A#A)) <=
          tr_arith_fin_place_abv k P m /\
          tr_arith_fin_place_abv k P (SND(d2:A#A)) <=
          tr_arith_fin_place_abv k P m
          ==> tr_arith_fin_place_abv k P (pbeal_x2_det k d1 d2) <=
              tr_arith_fin_place_abv k P m`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[pbeal_x2_det] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `max (tr_arith_fin_place_abv k P
             (ring_mul k (FST(d1:A#A)) (SND(d2:A#A))))
          (tr_arith_fin_place_abv k P (ring_mul k (SND d1) (FST d2)))` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC PBEAL_X2B_REAL1 THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_arith_fin_place_abv k P (pbeal_x2_det k (d1:A#A) d1) <=
    tr_arith_fin_place_abv k P (pbeal_x2_det k d1 d2) /\
    tr_arith_fin_place_abv k P (pbeal_x2_det k (d2:A#A) d2) <=
    tr_arith_fin_place_abv k P (pbeal_x2_det k d1 d2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[pbeal_x2_det; RING_SUB; RING_MUL; RING_RULE
     `(x1:A) IN ring_carrier r /\ x2 IN ring_carrier r
      ==> ring_sub r (ring_mul r x1 x2) (ring_mul r x2 x1) = ring_0 r`];
    ALL_TAC] THEN
  DISJ_CASES_TAC(ISPECL
   [`tr_arith_fin_place_abv k P (SND(d2:A#A))`;
    `tr_arith_fin_place_abv k P (SND(d1:A#A))`] REAL_LE_TOTAL)
  THENL
   [MATCH_MP_TAC PBEAL_X2B_LOCAL_SEL THEN EXISTS_TAC `d1:A#A` THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC PBEAL_X2B_LOCAL_SEL THEN EXISTS_TAC `d2:A#A` THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Sums and multiples; the global lift by strong approximation.              *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2B_IN_ADD = prove
 (`!(k:A ring) P (d1:A#A) (d2:A#A) (z:A#A) (z':A#A).
        number_field k /\ P IN tr_arith_fin_place k /\
        FST d1 IN ring_carrier k /\ SND d1 IN ring_carrier k /\
        FST d2 IN ring_carrier k /\ SND d2 IN ring_carrier k /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k /\
        FST z' IN ring_carrier k /\ SND z' IN ring_carrier k /\
        pbeal_x2_in k P d1 d2 z /\ pbeal_x2_in k P d1 d2 z'
        ==> pbeal_x2_in k P d1 d2
              (ring_add k (FST z) (FST z'),ring_add k (SND z) (SND z'))`,
  REWRITE_TAC[FORALL_PAIR_THM; pbeal_x2_in; pbeal_x2_det] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `P:A->bool`; `d11:A`; `d12:A`; `d21:A`; `d22:A`;
    `z1:A`; `z2:A`; `w1:A`; `w2:A`] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[PBEAL_X2B_DET_ID] THEN ASM_SMT_TAC[RING_SUB; RING_MUL;
    PBEAL_X2B_ABV]);;

let PBEAL_X2B_IN_MUL = prove
 (`!(k:A ring) P (d1:A#A) (d2:A#A) (z:A#A) a.
        number_field k /\ P IN tr_arith_fin_place k /\
        FST d1 IN ring_carrier k /\ SND d1 IN ring_carrier k /\
        FST d2 IN ring_carrier k /\ SND d2 IN ring_carrier k /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k /\
        a IN ring_carrier k /\ tr_arith_fin_place_abv k P a <= &1 /\
        pbeal_x2_in k P d1 d2 z
        ==> pbeal_x2_in k P d1 d2 (ring_mul k a (FST z),ring_mul k a (SND z))`,
  REWRITE_TAC[FORALL_PAIR_THM; pbeal_x2_in; pbeal_x2_det] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `P:A->bool`; `d11:A`; `d12:A`; `d21:A`; `d22:A`;
    `z1:A`; `z2:A`; `a:A`] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[PBEAL_X2B_DET_ID; RING_MUL; RING_SUB; PBEAL_X2B_ABV] THEN
  (CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
   MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[RING_MUL; RING_SUB; PBEAL_X2B_ABV]));;

let PBEAL_X2B_LIFT = prove
 (`!(k:A ring) s (d1:(A->bool)->A#A) (d2:(A->bool)->A#A) r1 b.
        number_field k /\ FINITE s /\ s SUBSET tr_arith_fin_place k /\
        (!P. P IN s
             ==> FST(d1 P) IN ring_carrier k /\ SND(d1 P) IN ring_carrier k /\
                 FST(d2 P) IN ring_carrier k /\ SND(d2 P) IN ring_carrier k /\
                 &0 < r1 P /\ r1 P <= &1 /\
                 (!a. a IN ring_carrier k /\
                      tr_arith_fin_place_abv k P a <= r1 P
                      ==> pbeal_x2_in k P (d1 P) (d2 P) (a,ring_0 k)) /\
                 (?l. l IN ring_carrier k /\
                      tr_arith_fin_place_abv k P l <= &1 /\
                      pbeal_x2_in k P (d1 P) (d2 P) (l,b))) /\
        b IN ring_carrier k
        ==> ?l. l IN ring_carrier(ring_of_integers k) /\
                !P. P IN s ==> pbeal_x2_in k P (d1 P) (d2 P) (l,b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?lp. !P. P IN s
             ==> (lp:(A->bool)->A) P IN ring_carrier k /\
                 tr_arith_fin_place_abv k P (lp P) <= &1 /\
                 pbeal_x2_in k P (d1 P) (d2 P) (lp P,b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!P:A->bool. P IN s ==> P IN tr_arith_fin_place k`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\P:A->bool. if P IN s then (lp:(A->bool)->A) P else ring_0 k`;
    `\P:A->bool. if P IN s then (r1:(A->bool)->real) P else &1`]
   TR_ARITH_FIN_PLACE_STRONG_APPROX) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_0];
      ASM_SMT_TAC[FINITE_SUBSET; TR_ARITH_FIN_PLACE_ABV_0];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `l:A` THEN
  SUBGOAL_THEN
   `!P. P IN s
        ==> tr_arith_fin_place_abv k P (ring_sub k l ((lp:(A->bool)->A) P)) <=
            r1 P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_IS_INTEGRAL_IFF] THEN
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(P:A->bool) IN s` THENL
     [SUBGOAL_THEN
       `l:A = ring_add k (ring_sub k l ((lp:(A->bool)->A) P)) (lp P)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `(a:A) IN ring_carrier r /\ b IN ring_carrier r
          ==> a = ring_add r (ring_sub r a b) b`) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SMT_TAC[RING_SUB; PBEAL_X2B_ABV];
      ASM_SMT_TAC[RING_SUB_RZERO]];
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`; `(d1:(A->bool)->A#A) P`;
      `(d2:(A->bool)->A#A) P`; `((lp:(A->bool)->A) P,b:A)`;
      `(ring_sub k l ((lp:(A->bool)->A) P),ring_0 k:A)`]
     PBEAL_X2B_IN_ADD) THEN
    ASM_SIMP_TAC[RING_SUB; RING_0; RING_ADD_RZERO; RING_RULE
     `(a:A) IN ring_carrier r /\ b IN ring_carrier r
      ==> ring_add r b (ring_sub r a b) = a`]]);;

(* ------------------------------------------------------------------------- *)
(* Cramer's rule and determinants of scaled frames.                          *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2B_BOX_ID = prove
 (`!(f:A ring) a1 a2 x1 x2 b11 b12 b21 b22.
        field f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        b11 IN ring_carrier f /\ b12 IN ring_carrier f /\
        b21 IN ring_carrier f /\ b22 IN ring_carrier f /\
        ~(ring_sub f (ring_mul f b11 b22) (ring_mul f b12 b21) = ring_0 f)
        ==> ring_sub f (ring_mul f (ring_mul f a1 b11) (ring_mul f a2 b22))
                       (ring_mul f (ring_mul f a1 b12) (ring_mul f a2 b21)) =
            ring_mul f (ring_mul f a1 a2)
              (ring_sub f (ring_mul f b11 b22) (ring_mul f b12 b21)) /\
            ring_sub f (ring_mul f x1 (ring_mul f a2 b22))
                       (ring_mul f x2 (ring_mul f a2 b21)) =
            ring_mul f a2 (ring_sub f (ring_mul f x1 b22) (ring_mul f x2 b21)) /\
            ring_sub f (ring_mul f (ring_mul f a1 b11) x2)
                       (ring_mul f (ring_mul f a1 b12) x1) =
            ring_mul f a1 (ring_sub f (ring_mul f b11 x2) (ring_mul f b12 x1)) /\
            x1 = ring_add f
                  (ring_mul f
                    (ring_div f
                      (ring_sub f (ring_mul f x1 b22) (ring_mul f x2 b21))
                      (ring_sub f (ring_mul f b11 b22) (ring_mul f b12 b21)))
                    b11)
                  (ring_mul f
                    (ring_div f
                      (ring_sub f (ring_mul f b11 x2) (ring_mul f b12 x1))
                      (ring_sub f (ring_mul f b11 b22) (ring_mul f b12 b21)))
                    b21) /\
            x2 = ring_add f
                  (ring_mul f
                    (ring_div f
                      (ring_sub f (ring_mul f x1 b22) (ring_mul f x2 b21))
                      (ring_sub f (ring_mul f b11 b22) (ring_mul f b12 b21)))
                    b12)
                  (ring_mul f
                    (ring_div f
                      (ring_sub f (ring_mul f b11 x2) (ring_mul f b12 x1))
                      (ring_sub f (ring_mul f b11 b22) (ring_mul f b12 b21)))
                    b22)`,
  FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* The index bound: representatives T1 x T2 for two ideals.                  *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2B_INDEX = prove
 (`!(k:A ring) s (d1:(A->bool)->A#A) (d2:(A->bool)->A#A).
        number_field k /\ FINITE s /\ s SUBSET tr_arith_fin_place k /\
        (!P. P IN s
             ==> FST(d1 P) IN ring_carrier(ring_of_integers k) /\
                 SND(d1 P) IN ring_carrier(ring_of_integers k) /\
                 FST(d2 P) IN ring_carrier(ring_of_integers k) /\
                 SND(d2 P) IN ring_carrier(ring_of_integers k) /\
                 ~(pbeal_x2_det k (d1 P) (d2 P) = ring_0 k))
        ==> ?R. FINITE R /\
                (!r. r IN R
                     ==> FST r IN ring_carrier(ring_of_integers k) /\
                         SND r IN ring_carrier(ring_of_integers k)) /\
                &(CARD R) <=
                product s (\P. inv(tr_arith_fin_place_abv k P
                                     (pbeal_x2_det k (d1 P) (d2 P)) pow
                                   tr_arith_fin_place_deg k P)) /\
                !x1 x2. x1 IN ring_carrier(ring_of_integers k) /\
                        x2 IN ring_carrier(ring_of_integers k)
                        ==> ?r. r IN R /\
                                !P. P IN s
                                    ==> pbeal_x2_in k P (d1 P) (d2 P)
                                          (ring_sub k x1 (FST r),
                                           ring_sub k x2 (SND r))`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC(SPEC_ALL PBEAL_X2R_OINT) THEN
  SUBGOAL_THEN
   `?r1 r2.
      !P. P IN s
          ==> (?y. y IN ring_carrier k /\ ~(y = ring_0 k) /\
                   tr_arith_fin_place_abv k P y <= &1 /\
                   tr_arith_fin_place_abv k P y = r1 P) /\
              (?y. y IN ring_carrier k /\ ~(y = ring_0 k) /\
                   tr_arith_fin_place_abv k P y <= &1 /\
                   tr_arith_fin_place_abv k P y = r2 P) /\
              r1 P * r2 P =
              tr_arith_fin_place_abv k P
                (pbeal_x2_det k ((d1:(A->bool)->A#A) P) (d2 P)) /\
              (!a. a IN ring_carrier k /\
                   tr_arith_fin_place_abv k P a <= r1 P
                   ==> pbeal_x2_in k P (d1 P) (d2 P) (a,ring_0 k)) /\
              (!b. b IN ring_carrier k /\
                   tr_arith_fin_place_abv k P b <= r2 P
                   ==> ?l. l IN ring_carrier k /\
                           tr_arith_fin_place_abv k P l <= &1 /\
                           pbeal_x2_in k P (d1 P) (d2 P) (l,b))`
  (X_CHOOSE_THEN `r1:(A->bool)->real`
    (X_CHOOSE_THEN `r2:(A->bool)->real` (LABEL_TAC "loc"))) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[PBEAL_X2B_LOCAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN s ==> &0 < (r1:(A->bool)->real) P /\ r1 P <= &1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_X2B_ABV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `r1:(A->bool)->real`]
    PBEAL_X2B_RADIUS_REPS) THEN
  (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `T1:A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t1"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `r2:(A->bool)->real`]
    PBEAL_X2B_RADIUS_REPS) THEN
  (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `T2:A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t2"))))) THEN
  EXISTS_TAC `(T1:A->bool) CROSS (T2:A->bool)` THEN
  ASM_SIMP_TAC[FINITE_CROSS; CARD_CROSS; FORALL_PAIR_THM; IN_CROSS] THEN
  REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    TRANS_TAC REAL_LE_TRANS `product s (\P. inv((r1:(A->bool)->real) P pow
      tr_arith_fin_place_deg (k:A ring) P)) * product s (\P. inv((r2:(A->bool)->real)
      P pow tr_arith_fin_place_deg k P))` THEN
    ASM_SMT_TAC[REAL_LE_MUL2; PRODUCT_MUL; REAL_EQ_IMP_LE; PRODUCT_EQ;
      REAL_INV_MUL; REAL_POW_MUL];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "t2" (MP_TAC o SPEC `x2:A`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `t2:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(t2:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `d1:(A->bool)->A#A`;
      `d2:(A->bool)->A#A`; `r1:(A->bool)->real`; `ring_sub k (x2:A) t2`]
     PBEAL_X2B_LIFT) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "t1" (MP_TAC o SPEC `ring_sub k (x1:A) l`) THEN
    (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `t1:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(t1:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `(t1:A,t2:A)` THEN ASM_REWRITE_TAC[IN_CROSS] THEN
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `P:A->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`; `(d1:(A->bool)->A#A) P`;
      `(d2:(A->bool)->A#A) P`; `(l:A,ring_sub k (x2:A) t2)`;
      `(ring_sub k (ring_sub k (x1:A) l) t1,ring_0 k:A)`]
     PBEAL_X2B_IN_ADD) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SIMP_TAC[RING_ADD_RZERO; RING_RULE
       `(a:A) IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r
        ==> ring_add r b (ring_sub r (ring_sub r a b) c) = ring_sub r a c`]]]);;
