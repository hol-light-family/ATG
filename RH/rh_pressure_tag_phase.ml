(* ========================================================================= *)
(* Signals vanishing at the zero row values, the image of a signal at a      *)
(* label as a power series over the field, and the algebra of phases         *)
(* (exponential substitutions): sums become products, compatibility with     *)
(* substitution and renaming.                                                *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_tag_local.ml, RH/rh_pressure_tag_exp.ml,         *)
(* RH/rh_pressure_bose_shift.ml).                                            *)
(*  - A signal x vanishes (the constant coefficient vanishes at every        *)
(*    label) if rh_signal_vanishes r Ls x (x l monomial_1 = ring_0 r for l   *)
(*    IN Ls). The lemmas assume the signals in the carrier of                *)
(*    rh_signal_ring r Ls Xs.                                                *)
(*  - The image of a signal x at a label l is the function                   *)
(*    rh_local_data_image D l x = rh_local_data_phi D o x l (a polynomial,   *)
(*    which is a power series without a coercion);                           *)
(*    RH_LOCAL_DATA_IMAGE_APPLY relates it to rh_signal_map.                 *)
(*  - Substitution into a series in one variable is rh_powser_subst, with    *)
(*    the condition rh_powser_has_subst; substitution for the variables of   *)
(*    a series in several variables is rh_mv_subst, with the condition       *)
(*    rh_mv_has_subst k Xs (RH/rh_pressure_bose_shift.ml); renaming of the   *)
(*    variables is rh_mv_rename and, for weights, rh_bose_weight_rename.     *)
(*    The multiple of a power series f by c is                               *)
(*    poly_mul k (poly_const k c) f.                                         *)
(*  - The identities between phases are identities in                        *)
(*    rh_bose_weight_ring k Ls Xs; the hypotheses are ring_char k = 0 and    *)
(*    valid local data (rh_local_data_valid r k p D).                        *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_tag_local.ml";;
needs "RH/rh_pressure_bose_shift.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Vanishing signals.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_signal_vanishes = new_definition
 `rh_signal_vanishes (r:A ring) (Ls:L->bool) (x:L->(X->num)->A) <=>
    !l. l IN Ls ==> x l monomial_1 = ring_0 r`;;

let RH_SIGNAL_VANISHES_ZERO = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        rh_signal_vanishes r Ls (ring_0 (rh_signal_ring r Ls Xs))`,
  SIMP_TAC[rh_signal_vanishes; RH_SIGNAL_RING; RESTRICTION; poly_0;
           poly_const]);;

let RH_SIGNAL_VANISHES_VAR = prove
 (`!(r:A ring) (Ls:L->bool) (x:X).
        rh_signal_vanishes r Ls (rh_signal_var r Ls x)`,
  SIMP_TAC[rh_signal_vanishes; RH_SIGNAL_VAR_APPLY; poly_var; MONOMIAL_VAR_1]);;

let RH_SIGNAL_VANISHES_RENAME = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) x (e:X->Y).
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\ rh_signal_vanishes r Ls x
        ==> rh_signal_vanishes r Ls (rh_signal_rename r Ls e x)`,
  SIMP_TAC[rh_signal_vanishes; RH_SIGNAL_RENAME_APPLY;
           RH_SIGNAL_VANISHES_RENAME_LEMMA]);;

let RH_SIGNAL_VANISHES_ADD = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) x y.
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        y IN ring_carrier (rh_signal_ring r Ls Xs) /\
        rh_signal_vanishes r Ls x /\ rh_signal_vanishes r Ls y
        ==> rh_signal_vanishes r Ls (ring_add (rh_signal_ring r Ls Xs) x y)`,
  ASM_SIMP_TAC[rh_signal_vanishes; RH_SIGNAL_RING; RESTRICTION; poly_add; RING_ADD_LZERO; RING_0]);;

let RH_SIGNAL_VANISHES_SUB = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) x y.
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        y IN ring_carrier (rh_signal_ring r Ls Xs) /\
        rh_signal_vanishes r Ls x /\ rh_signal_vanishes r Ls y
        ==> rh_signal_vanishes r Ls (ring_sub (rh_signal_ring r Ls Xs) x y)`,
  ASM_SIMP_TAC[rh_signal_vanishes; ring_sub; RH_SIGNAL_RING; RESTRICTION; poly_add; poly_neg;
    RING_NEG_0; RING_ADD_LZERO; RING_0]);;

let RH_SIGNAL_VANISHES_NEG = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) x.
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\ rh_signal_vanishes r Ls x
        ==> rh_signal_vanishes r Ls (ring_neg (rh_signal_ring r Ls Xs) x)`,
  ASM_SIMP_TAC[rh_signal_vanishes; RH_SIGNAL_RING; RESTRICTION; poly_neg; RING_NEG_0]);;

let RH_SIGNAL_VANISHES_MUL_LEFT = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) x y.
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        y IN ring_carrier (rh_signal_ring r Ls Xs) /\ rh_signal_vanishes r Ls y
        ==> rh_signal_vanishes r Ls (ring_mul (rh_signal_ring r Ls Xs) x y)`,
  ASM_SIMP_TAC[rh_signal_vanishes; RH_SIGNAL_RING; IN_ELIM_THM; RESTRICTION; POLY_RING;
    POLY_MUL_MONOMIAL_1; RING_MUL_RZERO; ring_polynomial; ring_powerseries]);;

let RH_SIGNAL_VANISHES_MUL_RIGHT = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) x y.
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        y IN ring_carrier (rh_signal_ring r Ls Xs) /\ rh_signal_vanishes r Ls x
        ==> rh_signal_vanishes r Ls (ring_mul (rh_signal_ring r Ls Xs) x y)`,
  ASM_SIMP_TAC[rh_signal_vanishes; RH_SIGNAL_RING; IN_ELIM_THM; RESTRICTION; POLY_RING;
    POLY_MUL_MONOMIAL_1; RING_MUL_LZERO; ring_polynomial; ring_powerseries]);;

let RH_SIGNAL_VANISHES_SMUL = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) x c.
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\ c IN ring_carrier r /\
        rh_signal_vanishes r Ls x
        ==> rh_signal_vanishes r Ls
              (ring_mul (rh_signal_ring r Ls Xs) (rh_signal_c r Ls (\l. c)) x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_SIGNAL_VANISHES_MUL_LEFT THEN
  ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM; rh_signal_c;
    REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION; POLY_CONST]);;

let RH_SIGNAL_VANISHES_POW = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) x n.
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        rh_signal_vanishes r Ls x /\ ~(n = 0)
        ==> rh_signal_vanishes r Ls (ring_pow (rh_signal_ring r Ls Xs) x n)`,
  ASM_SMT_TAC[num_CASES; ring_pow; RH_SIGNAL_VANISHES_MUL_RIGHT; RING_POW]);;

let RH_SIGNAL_VANISHES_SUM = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) (s:K->bool) z.
        FINITE s /\
        (!i. i IN s ==> z i IN ring_carrier (rh_signal_ring r Ls Xs) /\
                        rh_signal_vanishes r Ls (z i))
        ==> rh_signal_vanishes r Ls (ring_sum (rh_signal_ring r Ls Xs) s z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES; RH_SIGNAL_VANISHES_ZERO; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[RING_SUM_CLAUSES; RH_SIGNAL_VANISHES_ADD; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Images and phases.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_local_data_image = new_definition
 `rh_local_data_image (D:(A,B)rh_local_data) (l:L) (x:L->(X->num)->A) =
    rh_local_data_phi D o x l`;;

let RH_LOCAL_DATA_IMAGE_APPLY = prove
 (`!(D:(A,B)rh_local_data) (Ls:L->bool) l (x:L->(X->num)->A).
        l IN Ls
        ==> rh_local_data_image D l x = rh_signal_map Ls (rh_local_data_phi D) x l`,
  SIMP_TAC[rh_local_data_image; RH_SIGNAL_MAP_APPLY]);;

let RH_LOCAL_DATA_SIDES_IMAGE_HOM = prove
 (`!(r:A ring) (k:B ring) p D (Ls:L->bool) (Xs:X->bool) l.
        rh_local_data_valid r k p D /\ l IN Ls
        ==> ring_homomorphism (rh_signal_ring r Ls Xs,poly_ring k Xs)
                              (rh_local_data_image D l)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_local_data_image (D:(A,B)rh_local_data) (l:L) =
    (\x:L->(X->num)->B. x l) o rh_signal_map Ls (rh_local_data_phi D)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; o_THM; RH_LOCAL_DATA_IMAGE_APPLY];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `rh_signal_ring (k:B ring) (Ls:L->bool) (Xs:X->bool)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_SIGNAL_MAP; rh_local_data_valid];
    ASM_SIMP_TAC[rh_signal_ring; RING_HOMOMORPHISM_PRODUCT_PROJECTION]]);;

let RH_LOCAL_DATA_IMAGE_POLY = prove
 (`!(r:A ring) (k:B ring) p D (Ls:L->bool) (Xs:X->bool) l x.
        rh_local_data_valid r k p D /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\ l IN Ls
        ==> rh_local_data_image D l x IN ring_carrier (poly_ring k Xs)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RH_LOCAL_DATA_SIDES_IMAGE_HOM]);;

let RH_LOCAL_DATA_IMAGE_POWSER = prove
 (`!(r:A ring) (k:B ring) p D (Ls:L->bool) (Xs:X->bool) l x.
        rh_local_data_valid r k p D /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\ l IN Ls
        ==> rh_local_data_image D l x IN ring_carrier (powser_ring k Xs) /\
            rh_local_data_image D l x IN ring_carrier (powser_ring k (:X))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RH_LOCAL_DATA_IMAGE_POLY) THEN
  ASM_SIMP_TAC[POLY_RING_CLAUSES; POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
    RING_POLYNOMIAL_IMP_POWERSERIES]);;

let RH_LOCAL_DATA_IMAGE_RENAME = prove
 (`!(r:A ring) (k:B ring) p D (Ls:L->bool) (Xs:X->bool) l x (e:X->Y).
        rh_local_data_valid r k p D /\ FINITE Xs /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\ l IN Ls
        ==> rh_local_data_image D l (rh_signal_rename r Ls e x) =
            rh_mv_rename k e (rh_local_data_image D l x)`,
  ASM_SIMP_TAC[RH_LOCAL_DATA_IMAGE_APPLY; RH_SIGNAL_MAP_RENAME; rh_local_data_valid;
    RH_SIGNAL_RENAME_APPLY]);;

let RH_LOCAL_DATA_IMAGE_VAR = prove
 (`!(r:A ring) (k:B ring) p D (Ls:L->bool) l (x:X).
        rh_local_data_valid r k p D /\ l IN Ls
        ==> rh_local_data_image D l (rh_signal_var r Ls x) = poly_var k x`,
  ASM_SMT_TAC[rh_local_data_image; RH_SIGNAL_VAR_APPLY; POLY_COMPOSE_HOMOMORPHISM_VAR;
    rh_local_data_valid]);;

let RH_LOCAL_DATA_HAS_SUBST_IMAGE = prove
 (`!(r:A ring) (k:B ring) p D (Ls:L->bool) (Xs:X->bool) l x.
        rh_local_data_valid r k p D /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        rh_signal_vanishes r Ls x /\ l IN Ls
        ==> rh_powser_has_subst k (rh_local_data_image D l x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_POWSER_HAS_SUBST_ZERO THEN
  REWRITE_TAC[rh_local_data_image; o_THM] THEN
  ASM_SMT_TAC[rh_signal_vanishes; RING_HOMOMORPHISM_0; rh_local_data_valid]);;

let RH_LOCAL_DATA_PHASE_APPLY = prove
 (`!(k:B ring) Ls (D:(A,B)rh_local_data) n x l.
        l IN Ls
        ==> rh_local_data_phase k Ls D n x l =
            rh_powser_subst k (rh_local_data_image D l x)
                            (rh_local_data_exp k D n)`,
  SIMP_TAC[rh_local_data_phase; RESTRICTION; RH_LOCAL_DATA_IMAGE_APPLY]);;

let RH_LOCAL_DATA_EXP_IN = prove
 (`!k:B ring. rh_powser_exp k IN ring_carrier (powser_ring k (:1))`,
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
              rh_powser_exp] THEN
  ASM_SMT_TAC[RING_INV; RING_OF_NUM; INFINITE; FINITE_SUBSET; FINITE_1]);;

let RH_LOCAL_DATA_PHASE_EQ_EXP = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs n x l.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        rh_signal_vanishes r Ls x /\ l IN Ls
        ==> rh_local_data_phase k Ls D n x l =
            rh_powser_subst k
              (poly_mul k
                 (poly_const k (ring_mul k (rh_local_data_pi D)
                                  (ring_pow k (rh_local_data_s D) n)))
                 (rh_local_data_image D l x))
              (rh_powser_exp k)`,
  ASM_SIMP_TAC[RH_LOCAL_DATA_PHASE_APPLY; rh_local_data_valid; rh_local_data_exp; RH_SUBST_RESCALE;
    RING_MUL; RING_POW; RH_LOCAL_DATA_EXP_IN; RH_LOCAL_DATA_IMAGE_POWSER;
    RH_LOCAL_DATA_HAS_SUBST_IMAGE]);;

let RH_LOCAL_DATA_IMAGE_ADD = prove
 (`!(r:A ring) (k:B ring) p D (Ls:L->bool) (Xs:X->bool) l x y.
        rh_local_data_valid r k p D /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        y IN ring_carrier (rh_signal_ring r Ls Xs) /\ l IN Ls
        ==> rh_local_data_image D l (ring_add (rh_signal_ring r Ls Xs) x y) =
            poly_add k (rh_local_data_image D l x) (rh_local_data_image D l y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:L->(X->num)->A) l IN ring_carrier (poly_ring r Xs) /\
                (y:L->(X->num)->A) l IN ring_carrier (poly_ring r Xs)`
  MP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[RH_SIGNAL_RING; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial;
              ring_powerseries] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[rh_local_data_image; RH_SIGNAL_RING; RESTRICTION] THEN
  ASM_SMT_TAC[FUN_EQ_THM; o_THM; poly_add; RING_HOMOMORPHISM_ADD; rh_local_data_valid]);;

let RH_LOCAL_DATA_SCALED_IMAGE = prove
 (`!(r:A ring) (k:B ring) p D (Ls:L->bool) (Xs:X->bool) l x c.
        rh_local_data_valid r k p D /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        rh_signal_vanishes r Ls x /\ l IN Ls /\ c IN ring_carrier k
        ==> poly_mul k (poly_const k c) (rh_local_data_image D l x) IN
            ring_carrier (powser_ring k (:X)) /\
            rh_powser_has_subst k
              (poly_mul k (poly_const k c) (rh_local_data_image D l x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_IMAGE_POWSER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `poly_const k c IN ring_carrier (powser_ring (k:B ring) (:X))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; POWSER_RING_CLAUSES];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_POWSER_HAS_SUBST_ZERO THEN
  RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING_CLAUSES; IN_ELIM_THM]) THEN
  ASM_SIMP_TAC[POWSER_MUL_MONOMIAL_1] THEN
  SUBGOAL_THEN `rh_local_data_image (D:(A,B)rh_local_data) (l:L) (x:L->(X->num)->A)
                  (monomial_1:X->num) = ring_0 k`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_local_data_image; o_THM] THEN
    ASM_SMT_TAC[rh_signal_vanishes; RING_HOMOMORPHISM_0; rh_local_data_valid];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL_RZERO; ring_powerseries]);;

let RH_LOCAL_DATA_PHASE_ADD = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs n x y.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        y IN ring_carrier (rh_signal_ring r Ls Xs) /\
        rh_signal_vanishes r Ls x /\ rh_signal_vanishes r Ls y
        ==> rh_local_data_phase k Ls D n (ring_add (rh_signal_ring r Ls Xs) x y) =
            ring_mul (rh_bose_weight_ring k Ls Xs)
              (rh_local_data_phase k Ls D n x) (rh_local_data_phase k Ls D n y)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `Ls:idx->bool` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_local_data_phase; RESTRICTION_IN_EXTENSIONAL];
    REWRITE_TAC[RH_BOSE_WEIGHT_RING; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_WEIGHT_RING; RESTRICTION] THEN
  ABBREV_TAC `c = ring_mul (k:B ring) (rh_local_data_pi (D:(A,B)rh_local_data))
                    (ring_pow k (rh_local_data_s D) n)` THEN
  MP_TAC(SPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                `Ls:idx->bool`; `Xs:idx->bool`; `n:num`;
                `ring_add (rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool))
                   (x:idx->(idx->num)->A) y`; `l:idx`]
               RH_LOCAL_DATA_PHASE_EQ_EXP) THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_PHASE_EQ_EXP) THEN
  MP_TAC(SPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                `Ls:idx->bool`; `Xs:idx->bool`; `n:num`;
                `y:idx->(idx->num)->A`; `l:idx`] RH_LOCAL_DATA_PHASE_EQ_EXP) THEN
  ASM_SIMP_TAC[RING_ADD; RH_SIGNAL_VANISHES_ADD] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_IMAGE_ADD] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                 `Ls:idx->bool`; `Xs:idx->bool`; `l:idx`;
                 `x:idx->(idx->num)->A`] RH_LOCAL_DATA_IMAGE_POWSER) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                 `Ls:idx->bool`; `Xs:idx->bool`; `l:idx`;
                 `y:idx->(idx->num)->A`] RH_LOCAL_DATA_IMAGE_POWSER) THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`powser_ring (k:B ring) (:idx)`; `poly_const (k:B ring) c:(idx->num)->B`;
                 `rh_local_data_image (D:(A,B)rh_local_data) (l:idx)
                    (x:idx->(idx->num)->A)`;
                 `rh_local_data_image (D:(A,B)rh_local_data) (l:idx)
                    (y:idx->(idx->num)->A)`]
                RING_ADD_LDISTRIB) THEN
  ASM_SMT_TAC[POWSER_RING_CLAUSES; POWSER_CONST; RH_LOCAL_DATA_SCALED_IMAGE; RH_SUBST_EXP_ADD;
    RH_PRESSURE_TAG_EXP_Q_ALGEBRA; RING_MUL; rh_local_data_valid; RING_POW]);;

let RH_LOCAL_DATA_PHASE_ZERO = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs n.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D
        ==> rh_local_data_phase k Ls D n (ring_0 (rh_signal_ring r Ls Xs)) =
            ring_1 (rh_bose_weight_ring k Ls Xs)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `Ls:idx->bool` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_local_data_phase; RESTRICTION_IN_EXTENSIONAL];
    REWRITE_TAC[RH_BOSE_WEIGHT_RING; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_WEIGHT_RING; RESTRICTION] THEN
  MP_TAC(SPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                `Ls:idx->bool`; `Xs:idx->bool`; `n:num`;
                `ring_0 (rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool))`;
                `l:idx`] RH_LOCAL_DATA_PHASE_EQ_EXP) THEN
  ASM_REWRITE_TAC[RING_0; RH_SIGNAL_VANISHES_ZERO] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `rh_local_data_image (D:(A,B)rh_local_data) (l:idx)
      (ring_0 (rh_signal_ring (r:A ring) Ls (Xs:idx->bool))) = poly_0 k`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[rh_local_data_image; RH_SIGNAL_RING; RESTRICTION] THEN
    ASM_SMT_TAC[FUN_EQ_THM; o_THM; poly_0; poly_const; RING_HOMOMORPHISM_0;
      rh_local_data_valid];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (k:B ring) (rh_local_data_pi (D:(A,B)rh_local_data))
      (ring_pow k (rh_local_data_s D) n) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; rh_local_data_valid; RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (k:B ring) (:idx)`;
                 `poly_const (k:B ring)
                    (ring_mul k (rh_local_data_pi (D:(A,B)rh_local_data))
                       (ring_pow k (rh_local_data_s D) n)):(idx->num)->B`]
                RING_MUL_RZERO) THEN
  ASM_REWRITE_TAC[CONJUNCT2 POWSER_RING_CLAUSES; POWSER_CONST] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RH_LOCAL_DATA_SUBST_ZERO]);;

let RH_LOCAL_DATA_PHASE_MUL_NEG = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs n x.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\ rh_signal_vanishes r Ls x
        ==> ring_mul (rh_bose_weight_ring k Ls Xs)
              (rh_local_data_phase k Ls D n x)
              (rh_local_data_phase k Ls D n (ring_neg (rh_signal_ring r Ls Xs) x)) =
            ring_1 (rh_bose_weight_ring k Ls Xs)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                `Ls:idx->bool`; `Xs:idx->bool`; `n:num`; `x:idx->(idx->num)->A`;
                `ring_neg (rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool))
                   (x:idx->(idx->num)->A)`] RH_LOCAL_DATA_PHASE_ADD) THEN
  ASM_SIMP_TAC[RING_NEG; RH_SIGNAL_VANISHES_NEG; RING_ADD_RNEG] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RH_LOCAL_DATA_PHASE_ZERO]);;

let RH_LOCAL_DATA_SUBST_IN = prove
 (`!(k:B ring) (Xs:X->bool) h e.
        h IN ring_carrier (powser_ring k Xs) /\
        (!a. coeff a e IN ring_carrier k)
        ==> rh_powser_subst k h e IN ring_carrier (powser_ring k Xs)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. poly_pow k h n IN ring_carrier (powser_ring (k:B ring) (Xs:X->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW; POWSER_RING_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_POWSER_SUBST_POWERSERIES THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(h:(X->num)->B) IN ring_carrier (powser_ring k Xs)` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[poly_vars; SUBSET; IN_UNIONS; IN_ELIM_THM] THEN
  X_GEN_TAC `v:X` THEN
  DISCH_THEN(X_CHOOSE_THEN `t:X->bool` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `m:X->num` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `~(rh_powser_subst (k:B ring) (h:(X->num)->B) e m = ring_0 k)` THEN
  REWRITE_TAC[rh_powser_subst] THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `poly_pow k (h:(X->num)->B) j m = ring_0 k` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; poly_vars; SUBSET;
                IN_UNIONS; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC RING_MUL_RZERO THEN ASM_REWRITE_TAC[]]);;

let RH_LOCAL_DATA_PHASE_IN = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs n x.
        rh_local_data_valid r k p D /\
        x IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_local_data_phase k Ls D n x IN
            ring_carrier (rh_bose_weight_ring k Ls Xs)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RH_BOSE_WEIGHT_RING; IN_ELIM_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[rh_local_data_phase; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_PHASE_APPLY] THEN
  MATCH_MP_TAC RH_LOCAL_DATA_SUBST_IN THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_IMAGE_POWSER];
    REWRITE_TAC[coeff; rh_local_data_exp; rh_powser_rescale; rh_powser_exp] THEN
    ASM_SMT_TAC[RING_MUL; RING_INV; RING_OF_NUM; RING_POW; rh_local_data_valid]]);;

let RH_LOCAL_DATA_PHASE_SUM = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs n (s:K->bool) z.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D /\
        FINITE s /\
        (!i. i IN s ==> z i IN ring_carrier (rh_signal_ring r Ls Xs) /\
                        rh_signal_vanishes r Ls (z i))
        ==> rh_local_data_phase k Ls D n (ring_sum (rh_signal_ring r Ls Xs) s z) =
            ring_product (rh_bose_weight_ring k Ls Xs) s
              (\i. rh_local_data_phase k Ls D n (z i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_PRODUCT_CLAUSES; FORALL_IN_INSERT; RH_LOCAL_DATA_PHASE_ZERO;
    RH_LOCAL_DATA_PHASE_IN; RH_LOCAL_DATA_PHASE_ADD; RING_SUM; RH_SIGNAL_VANISHES_SUM]);;

let RH_LOCAL_DATA_PUSH_DEG = prove
 (`!(f:X->Y) m.
        FINITE(monomial_vars m)
        ==> monomial_deg (rh_mv_push f m) = monomial_deg m`,
  MATCH_ACCEPT_TAC RH_BOSE_SB_PUSH_DEG);;

let RH_LOCAL_DATA_RENAME_CONST_TERM = prove
 (`!(k:B ring) (e:X->Y) h.
        h monomial_1 IN ring_carrier k
        ==> rh_mv_rename k e h monomial_1 = h monomial_1`,
  MATCH_ACCEPT_TAC RH_BOSE_SB_RENAME_CONST_TERM);;

let RH_LOCAL_DATA_RENAME_SUBST = prove
 (`!(k:B ring) (Xs:X->bool) (e:X->Y) h E.
        FINITE Xs /\ h IN ring_carrier (powser_ring k Xs) /\
        h monomial_1 = ring_0 k /\ (!a. coeff a E IN ring_carrier k)
        ==> rh_mv_rename k e (rh_powser_subst k h E) =
            rh_powser_subst k (rh_mv_rename k e h) E`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP POWSER_RING_IMP_POWERSERIES (ASSUME
   `(h:(X->num)->B) IN ring_carrier (powser_ring k Xs)`)) THEN
  SUBGOAL_THEN `rh_mv_rename (k:B ring) (e:X->Y) h monomial_1 = ring_0 k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_LOCAL_DATA_RENAME_CONST_TERM; RING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `e:X->Y`; `h:(X->num)->B`]
    RH_MV_RENAME_POWERSERIES) THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:Y->num` THEN
  ASM_CASES_TAC `FINITE(monomial_vars(n:Y->num))` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`k:B ring`;
                   `rh_mv_rename (k:B ring) (e:X->Y) (h:(X->num)->B)`;
                   `E:(1->num)->B`] RH_POWSER_SUBST_POWERSERIES) THEN
    ASM_SMT_TAC[RH_MV_RENAME_POWERSERIES; ring_powerseries; INFINITE]] THEN
  ABBREV_TAC `d = monomial_deg(n:Y->num)` THEN
  SUBGOAL_THEN
   `!a. ring_pow (powser_ring (k:B ring) Xs) (h:(X->num)->B) a IN
        ring_carrier (powser_ring k Xs)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. poly_const (k:B ring) (coeff a (E:(1->num)->B)) IN
        ring_carrier (powser_ring k (Xs:X->bool))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ring_sum (powser_ring (k:B ring) (Xs:X->bool)) {a | a < 1 + d}
          (\a. ring_mul (powser_ring k Xs) (poly_const k (coeff a E))
                 (ring_pow (powser_ring k Xs) (h:(X->num)->B) a)) m =
        ring_sum k {a | a < 1 + d}
          (\a. ring_mul k (coeff a E) (poly_pow k h a m))` ASSUME_TAC THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RH_POWSER_RING_SUM_COEFF o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[POWSER_RING_CLAUSES; POWSER_MUL_CONST; RING_POWERSERIES_POW];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `rh_mv_rename (k:B ring) (e:X->Y) (ring_sum (powser_ring k Xs) {a | a < 1 + d}
    (\a. ring_mul (powser_ring k Xs) (poly_const k (coeff a E)) (ring_pow (powser_ring k Xs)
    (h:(X->num)->B) a))) n` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_mv_rename] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `m:X->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[RH_POWSER_SUBST_TRUNC;
      RING_POW_1; RING_0; RH_LOCAL_DATA_PUSH_DEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (k:B ring) (Xs:X->bool)`;
                 `powser_ring (k:B ring) (:Y)`;
                 `rh_mv_rename (k:B ring) (e:X->Y)`; `{a:num | a < 1 + d}`;
                 `\a. (poly_const (k:B ring) (coeff a (E:(1->num)->B))
                       :(X->num)->B)`;
                 `\a. ring_pow (powser_ring (k:B ring) Xs) (h:(X->num)->B) a`]
                RING_HOMOMORPHISM_SUM_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_MV_RENAME_POWSER_HOM; IN_UNIV; FINITE_NUMSEG_LT];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  SUBGOAL_THEN
   `!i. rh_mv_rename (k:B ring) (e:X->Y) (ring_pow (powser_ring k Xs) h i) =
        ring_pow (powser_ring k (:Y)) (rh_mv_rename k e h) i`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`powser_ring (k:B ring) (Xs:X->bool)`;
                   `powser_ring (k:B ring) (:Y)`;
                   `rh_mv_rename (k:B ring) (e:X->Y)`] RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[RH_MV_RENAME_POWSER_HOM; IN_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_MV_RENAME_CONST] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_POWSER_RING_SUM_COEFF o
    lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SIMP_TAC[RING_MUL; POWSER_CONST; RING_POW;
      POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[CONJUNCT2 POWSER_RING_CLAUSES; POWSER_MUL_CONST; RING_POWERSERIES_POW] THEN
  ASM_SMT_TAC[RH_POWSER_SUBST_TRUNC; RING_POW_1; RING_0; LE_REFL]);;

let RH_LOCAL_DATA_MV_SUBST_SUBST = prove
 (`!(k:B ring) (a:X->(Y->num)->B) V h E.
        FINITE V /\
        (!x. x IN V
             ==> a x IN ring_carrier (powser_ring k (:Y)) /\
                 ?N. ring_pow k (a x monomial_1) N = ring_0 k) /\
        h IN ring_carrier (powser_ring k V) /\ h monomial_1 = ring_0 k /\
        (!j. coeff j E IN ring_carrier k)
        ==> rh_mv_subst k a (rh_powser_subst k h E) =
            rh_powser_subst k (rh_mv_subst k a h) E`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `a:X->(Y->num)->B`; `V:X->bool`]
      RH_BOSE_MV_SUBST_HOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
     (ASSUME `!x:X. x IN V
                 ==> (a:X->(Y->num)->B) x IN ring_carrier (powser_ring k (:Y)) /\
                     ?N. ring_pow k (a x monomial_1) N = ring_0 k`)) THEN
    DISCH_THEN(X_CHOOSE_TAC `NN:X->num`) THEN
  ASSUME_TAC(MATCH_MP POWSER_RING_IMP_POWERSERIES (ASSUME
   `(h:(X->num)->B) IN ring_carrier (powser_ring k V)`)) THEN
  SUBGOAL_THEN `ring_powerseries k (rh_mv_subst (k:B ring) (a:X->(Y->num)->B) h)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `a:X->(Y->num)->B`; `h:(X->num)->B`]
        RH_BOSE_MV_SUBST_IN) THEN
      ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:Y->num` THEN
    ASM_CASES_TAC `FINITE(monomial_vars(m:Y->num))` THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`k:B ring`;
                     `rh_mv_subst (k:B ring) (a:X->(Y->num)->B) (h:(X->num)->B)`;
                     `E:(1->num)->B`] RH_POWSER_SUBST_POWERSERIES) THEN
      ASM_REWRITE_TAC[ring_powerseries; INFINITE] THEN
      DISCH_THEN(MP_TAC o SPEC `m:Y->num` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:B ring`; `a:X->(Y->num)->B`;
                     `rh_powser_subst (k:B ring) (h:(X->num)->B) E`]
        RH_BOSE_MV_SUBST_IN) THEN
      ASM_SIMP_TAC[RH_POWSER_SUBST_POWERSERIES; POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries;
        INFINITE]] THEN
  ABBREV_TAC `D = monomial_deg(m:Y->num)` THEN
    ABBREV_TAC `KK = nsum V (\x:X. NN x + D)` THEN
  SUBGOAL_THEN
     `!j. ring_pow (powser_ring (k:B ring) V) (h:(X->num)->B) j IN
          ring_carrier (powser_ring k V)` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
     `!j. poly_const (k:B ring) (coeff j (E:(1->num)->B)) IN
          ring_carrier (powser_ring k (V:X->bool))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN
     `!n. ring_sum (powser_ring (k:B ring) (V:X->bool)) {j | j < 1 + KK}
            (\j. ring_mul (powser_ring k V) (poly_const k (coeff j E))
                   (ring_pow (powser_ring k V) (h:(X->num)->B) j)) n =
          ring_sum k {j | j < 1 + KK}
            (\j. ring_mul k (coeff j E) (poly_pow k h j n))` ASSUME_TAC THENL
     [GEN_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RH_POWSER_RING_SUM_COEFF o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[FINITE_NUMSEG_LT; RING_MUL];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[POWSER_RING_CLAUSES; POWSER_MUL_CONST; RING_POWERSERIES_POW];
      ALL_TAC] THEN
  (TRANS_TAC EQ_TRANS `rh_mv_subst (k:B ring) (a:X->(Y->num)->B) (ring_sum (powser_ring k V) {j | j
     < 1 + KK} (\j. ring_mul (powser_ring k V) (poly_const k (coeff j E)) (ring_pow (powser_ring k
     V) (h:(X->num)->B) j))) m` THEN
    CONJ_TAC) THENL
   [MATCH_MP_TAC RH_BOSE_MV_SUBST_TRUNC_EQ THEN
    MAP_EVERY EXISTS_TAC [`V:X->bool`; `NN:X->num`; `D:num`; `KK:num`] THEN
    ASM_REWRITE_TAC[LE_REFL; RING_SUM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_LOCAL_DATA_SUBST_IN THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `n:X->num` THEN STRIP_TAC THEN
      MATCH_MP_TAC RH_POWSER_SUBST_TRUNC THEN
      ASM_SIMP_TAC[RING_POW_1; RING_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (k:B ring) (V:X->bool)`;
                   `powser_ring (k:B ring) (:Y)`;
                   `rh_mv_subst (k:B ring) (a:X->(Y->num)->B)`; `{j:num | j < 1 + KK}`;
                   `\j. (poly_const (k:B ring) (coeff j (E:(1->num)->B))
                         :(X->num)->B)`;
                   `\j. ring_pow (powser_ring (k:B ring) V) (h:(X->num)->B) j`]
                  RING_HOMOMORPHISM_SUM_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT];
      DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  SUBGOAL_THEN
     `!j. rh_mv_subst (k:B ring) (a:X->(Y->num)->B)
            (ring_pow (powser_ring k V) h j) =
          ring_pow (powser_ring k (:Y)) (rh_mv_subst k a h) j`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_POW];
      ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_MV_SUBST_CONST] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_POWSER_RING_SUM_COEFF o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SIMP_TAC[RING_MUL; POWSER_CONST; RING_POW;
        POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[CONJUNCT2 POWSER_RING_CLAUSES; POWSER_MUL_CONST; RING_POWERSERIES_POW] THEN
  CONV_TAC SYM_CONV THEN REWRITE_TAC[rh_powser_subst] THEN
    MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_ELIM_THM; NOT_LT] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `poly_pow k (rh_mv_subst (k:B ring) (a:X->(Y->num)->B) h) j m = ring_0 k`
    SUBST1_TAC THENL
     [ALL_TAC; MATCH_MP_TAC RING_MUL_RZERO THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `poly_pow k (rh_mv_subst (k:B ring) (a:X->(Y->num)->B) h) j =
      ring_pow (powser_ring k (:Y)) (rh_mv_subst k a h) j`
    SUBST1_TAC THENL [REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
    REWRITE_TAC[GSYM(ASSUME
     `!j. rh_mv_subst (k:B ring) (a:X->(Y->num)->B)
            (ring_pow (powser_ring k V) h j) =
          ring_pow (powser_ring k (:Y)) (rh_mv_subst k a h) j`)] THEN
  TRANS_TAC EQ_TRANS `rh_mv_subst (k:B ring) (a:X->(Y->num)->B) (poly_0 k) m` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_BOSE_MV_SUBST_TRUNC_EQ THEN
      MAP_EVERY EXISTS_TAC [`V:X->bool`; `NN:X->num`; `D:num`; `KK:num`] THEN
      ASM_REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
       [MP_TAC(ISPEC `powser_ring (k:B ring) (V:X->bool)` RING_0) THEN
        REWRITE_TAC[CONJUNCT2 POWSER_RING_CLAUSES];
        X_GEN_TAC `n:X->num` THEN STRIP_TAC THEN
        REWRITE_TAC[CONJUNCT2 POWSER_RING_CLAUSES; poly_0; poly_const; COND_ID] THEN
        ASM_SMT_TAC[RH_POWSER_ORDER_POW]];
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; POWSER_RING_CLAUSES; poly_0; poly_const]]);;

let RH_LOCAL_DATA_SUBST_PHASE = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs n x l (zz:idx->(Y->num)->B).
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        rh_signal_vanishes r Ls x /\ l IN Ls /\
        rh_mv_has_subst k Xs zz /\
        (!y. y IN Xs ==> zz y IN ring_carrier (powser_ring k (:Y)))
        ==> rh_mv_subst k zz (rh_local_data_phase k Ls D n x l) =
            rh_powser_subst k (rh_mv_subst k zz (rh_local_data_image D l x))
                            (rh_local_data_exp k D n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_LOCAL_DATA_PHASE_APPLY] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                 `Ls:idx->bool`; `Xs:idx->bool`; `l:idx`;
                 `x:idx->(idx->num)->A`] RH_LOCAL_DATA_IMAGE_POLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_LOCAL_DATA_MV_SUBST_SUBST THEN
  EXISTS_TAC `poly_vars (k:B ring)
                (rh_local_data_image (D:(A,B)rh_local_data) (l:idx)
                   (x:idx->(idx->num)->A))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_POLY_VARS];
    ASM_SMT_TAC[IN_POLY_RING_CARRIER; rh_mv_has_subst];
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                   `Ls:idx->bool`; `Xs:idx->bool`; `l:idx`;
                   `x:idx->(idx->num)->A`] RH_LOCAL_DATA_IMAGE_POWSER) THEN
    ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_REFL];
    REWRITE_TAC[rh_local_data_image; o_THM] THEN
    ASM_SMT_TAC[rh_signal_vanishes; RING_HOMOMORPHISM_0; rh_local_data_valid];
    REWRITE_TAC[coeff; rh_local_data_exp; rh_powser_rescale; rh_powser_exp] THEN
    ASM_SMT_TAC[RING_MUL; RING_INV; RING_OF_NUM; RING_POW; rh_local_data_valid]]);;

let RH_LOCAL_DATA_RENAME_PHASE = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs n x (e:idx->idx).
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D /\
        FINITE Xs /\ x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        rh_signal_vanishes r Ls x
        ==> rh_bose_weight_rename k Ls e (rh_local_data_phase k Ls D n x) =
            rh_local_data_phase k Ls D n (rh_signal_rename r Ls e x)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `l:idx` THEN ASM_CASES_TAC `(l:idx) IN Ls` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[rh_bose_weight_rename; rh_local_data_phase; RESTRICTION]] THEN
  ASM_SIMP_TAC[rh_bose_weight_rename; RESTRICTION; RH_LOCAL_DATA_PHASE_APPLY;
    RH_LOCAL_DATA_IMAGE_RENAME] THEN
  MATCH_MP_TAC RH_LOCAL_DATA_RENAME_SUBST THEN EXISTS_TAC `Xs:idx->bool` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_IMAGE_POWSER];
    REWRITE_TAC[rh_local_data_image; o_THM] THEN
    ASM_SMT_TAC[rh_signal_vanishes; RING_HOMOMORPHISM_0; rh_local_data_valid];
    REWRITE_TAC[coeff; rh_local_data_exp; rh_powser_rescale; rh_powser_exp] THEN
    ASM_SMT_TAC[RING_MUL; RING_INV; RING_OF_NUM; RING_POW; rh_local_data_valid]]);;
