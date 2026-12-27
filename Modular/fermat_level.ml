(* ========================================================================= *)
(* The theta coordinates s, t of the Fermat quartic under the congruence     *)
(* subgroups Gamma_0(4), Gamma_0(16), Gamma_0(32) and Gamma_0(64).           *)
(*                                                                           *)
(* The functions fermat_s and fermat_t of Modular/fermat_theta.ml are the    *)
(* quotients theta_2 / theta_3 and theta_4 / theta_3 of Jacobi's theta       *)
(* constants in the variable 8 z, and s^4 + t^4 = 1. Here Gamma_0(n) is      *)
(* congruence_subgroup_0 n, a matrix g with the rows (a,b) and (c,d) acts by *)
(* fractional_linear g z = (a z + b) / (c z + d), and i^m is                 *)
(* complex_zpow ii m for an integer m.                                       *)
(*                                                                           *)
(*   FERMAT_THETA_LOWER_UNIPOTENT, FERMAT_THETA_LOWER_UNIPOTENT_INV: the     *)
(*     substitutions z |-> z / (1 - 16 z) and z |-> z / (1 + 16 z) map the   *)
(*     upper half-plane to itself, leave s unchanged and multiply t by i and *)
(*     by -i. They are the conjugates of the translations by 1/4 and -1/4    *)
(*     under the involution z |-> -1 / (64 z), which exchanges s and t.      *)
(*   COMPLEX_ZPOW_II_CONG: i^m = i^n if m and n are congruent modulo 4.      *)
(*   INT_ODD_SQUARE_MOD_4, CONGRUENCE_SUBGROUP_0_4_CHARACTERS: the square of *)
(*     an odd integer is 1 modulo 4; hence the integers a b and -(c / 4) d   *)
(*     are additive modulo 4 on Gamma_0(4), that is, g |-> i^(a b) and       *)
(*     g |-> i^(-(c / 4) d) are characters of Gamma_0(4).                    *)
(*   FERMAT_THETA_GAMMA0_4: in the variable w = 4 z the two functions        *)
(*     transform under Gamma_0(4) by these characters,                       *)
(*       s(g w / 4) = i^(a b) s(w / 4),                                      *)
(*       t(g w / 4) = i^(-(c / 4) d) t(w / 4).                               *)
(*     The proof is an induction over the generators of Gamma_0(4)           *)
(*     (CONGRUENCE_SUBGROUP_0_4_GENERATED): for the translation w |-> w + 1  *)
(*     the law is the shift of s and t by 1/4, for w |-> w / (4 w + 1) it is *)
(*     the lower unipotent substitution, and -I acts trivially.              *)
(*   FERMAT_THETA_GAMMA0_16: s is invariant under Gamma_0(16), and           *)
(*     t(g z) = i^(-(c / 16) d) t(z) there.                                  *)
(*   FERMAT_THETA_GAMMA0_32: on Gamma_0(32) the factor of t is 1 if 64       *)
(*     divides c, and -1 otherwise.                                          *)
(*   FERMAT_THETA_INVARIANT_32, FERMAT_THETA_INVARIANT: s and t^2 are        *)
(*     invariant under Gamma_0(32), and s and t under Gamma_0(64).           *)
(*                                                                           *)
(* So z |-> (s(z), t(z)) is constant on the orbits of Gamma_0(64) and maps   *)
(* the upper half-plane to the Fermat quartic, and z |-> (s(z), t(z)^2) is   *)
(* constant on the orbits of Gamma_0(32).                                    *)
(*                                                                           *)
(* The transformation laws of the theta constants under the modular          *)
(* substitutions are classical: C. G. J. Jacobi, Fundamenta nova theoriae    *)
(* functionum ellipticarum; D. Mumford, Tata Lectures on Theta I, Chapter I. *)
(* ========================================================================= *)

needs "Modular/fermat_theta.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The lower unipotent substitutions z |-> z / (1 - 16 z) and                *)
(* z |-> z / (1 + 16 z). With W(z) = -1 / (64 z) they are                    *)
(* z |-> W(W(z) + 1/4) and z |-> W(W(z) - 1/4); W exchanges s and t, and the *)
(* translation by 1/4 multiplies s by i and leaves t unchanged.              *)
(* ------------------------------------------------------------------------- *)

let FERMAT_THETA_LOWER_UNIPOTENT = prove
 (`!z. z IN upper_halfplane
       ==> z / (Cx(&1) - Cx(&16) * z) IN upper_halfplane /\
           fermat_s(z / (Cx(&1) - Cx(&16) * z)) = fermat_s z /\
           fermat_t(z / (Cx(&1) - Cx(&16) * z)) = ii * fermat_t z`,
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ABBREV_TAC `u = --inv(Cx(&64) * z) + Cx(&1 / &4)` THEN
  SUBGOAL_THEN `z / (Cx(&1) - Cx(&16) * z) = --inv(Cx(&64) * u)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(z = Cx(&0)) /\ ~(Cx(&1) - Cx(&16) * z = Cx(&0))`
    MP_TAC THENL
     [ASM_SMT_TAC[IM_CX; IM_SUB; IM_MUL_CX; IN_UPPER_HALFPLANE];
      EXPAND_TAC "u" THEN REWRITE_TAC[CX_DIV] THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  ASM_SMT_TAC[FERMAT_THETA_FRICKE; FERMAT_THETA_QUARTER_SHIFT;
    FRICKE_IN_UPPER_HALFPLANE; IN_UPPER_HALFPLANE; IM_ADD; IM_CX]);;

let FERMAT_THETA_LOWER_UNIPOTENT_INV = prove
 (`!z. z IN upper_halfplane
       ==> z / (Cx(&1) + Cx(&16) * z) IN upper_halfplane /\
           fermat_s(z / (Cx(&1) + Cx(&16) * z)) = fermat_s z /\
           fermat_t(z / (Cx(&1) + Cx(&16) * z)) = --ii * fermat_t z`,
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ABBREV_TAC `u = --inv(Cx(&64) * z) - Cx(&1 / &4)` THEN
  SUBGOAL_THEN `u IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_SUB; IM_CX; FRICKE_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN `z / (Cx(&1) + Cx(&16) * z) = --inv(Cx(&64) * u)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(z = Cx(&0)) /\ ~(Cx(&1) + Cx(&16) * z = Cx(&0))`
    MP_TAC THENL
     [ASM_SMT_TAC[IM_CX; IM_ADD; IM_MUL_CX; IN_UPPER_HALFPLANE];
      EXPAND_TAC "u" THEN REWRITE_TAC[CX_DIV] THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPEC `u:complex` FERMAT_THETA_FRICKE) THEN
  MP_TAC(SPEC `u:complex` FERMAT_THETA_QUARTER_SHIFT) THEN
  MP_TAC(SPEC_ALL FERMAT_THETA_FRICKE) THEN
  SUBGOAL_THEN `u + Cx(&1 / &4) = --inv(Cx(&64) * z)` SUBST1_TAC THENL
   [EXPAND_TAC "u" THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SIMP_TAC[FRICKE_IN_UPPER_HALFPLANE; ARITH_EQ] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The integer powers of i depend on the exponent modulo 4 only.             *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_ZPOW_II_CONG = prove
 (`!m n. (m == n) (mod &4) ==> complex_zpow ii m = complex_zpow ii n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (SUBST1_TAC o MATCH_MP (INT_ARITH
   `m - n:int = &4 * d ==> m = n + &4 * d`))) THEN
  SIMP_TAC[COMPLEX_ZPOW_ADD; II_NZ; GSYM COMPLEX_ZPOW_ZPOW;
    COMPLEX_ZPOW_NUM] THEN
  SUBGOAL_THEN `ii pow 4 = Cx(&1)` SUBST1_TAC THENL
   [MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[COMPLEX_ZPOW_ONE; COMPLEX_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Two characters of Gamma_0(4). For g with the rows (a,b) and (c,d) in      *)
(* Gamma_0(4) the integers a b and -(c / 4) d are additive modulo 4 in g:    *)
(* modulo 4 the upper left entry of g h is a a' and its lower right entry is *)
(* d d', the entries a and d are odd, so that a^2 = d^2 = 1, and             *)
(* a' d' = 1.                                                                *)
(* ------------------------------------------------------------------------- *)

let INT_ODD_SQUARE_MOD_4 = prove
 (`!a:int. ~(&2 divides a) ==> (a * a == &1) (mod &4)`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_2_DIVIDES] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int`; `&2:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
  ABBREV_TAC `q = a div &2` THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[int_congruent] THEN EXISTS_TAC `q * q + q:int` THEN
  INT_ARITH_TAC);;

let CONGRUENCE_SUBGROUP_0_4_CHARACTERS = prove
 (`!g h. g IN congruence_subgroup_0 4 /\ h IN congruence_subgroup_0 4
         ==> ((group_mul modular_group g h)$1$1 *
              (group_mul modular_group g h)$1$2 ==
              g$1$1 * g$1$2 + h$1$1 * h$1$2) (mod &4) /\
             (--((group_mul modular_group g h)$2$1 div &4 *
                 (group_mul modular_group g h)$2$2) ==
              --(g$2$1 div &4 * g$2$2) + --(h$2$1 div &4 * h$2$2)) (mod &4)`,
  let lemma = INTEGER_RULE
   `!n a b d a' b' d' k k':int.
        (a * a == &1) (mod n) /\ (d * d == &1) (mod n) /\
        a * d - b * n * k = &1 /\ a' * d' - b' * n * k' = &1
        ==> ((a * a' + b * n * k') * (a * b' + b * d') == a * b + a' * b')
            (mod n) /\
            (--((k * a' + d * k') * ((n * k) * b' + d * d')) ==
             --(k * d) + --(k' * d')) (mod n)` in
  REWRITE_TAC[FORALL_RING_MAT2; MODULAR_GROUP; RING_MAT2_COMPONENT;
              IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k':int` SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC) THEN
  SIMP_TAC[INT_ARITH `(&4 * k) * a' + d * &4 * k':int = &4 * (k * a' + d *
    k')`; INT_DIV_MUL; INT_OF_NUM_EQ; ARITH_EQ] THEN
  MATCH_MP_TAC lemma THEN ASM_SMT_TAC[INT_ODD_SQUARE_MOD_4; INT_2_DIVIDES_SUB;
    INT_2_DIVIDES_MUL; INT_REM_EQ_0]);;

let FERMAT_THETA_GAMMA0_4_LEMMA_SHIFT = prove
 (`!w. w IN upper_halfplane
       ==> (fermat_s((w + Cx(&1)) / Cx(&4)) = ii * fermat_s(w / Cx(&4)) /\
            fermat_t((w + Cx(&1)) / Cx(&4)) = fermat_t(w / Cx(&4))) /\
           (fermat_s((w - Cx(&1)) / Cx(&4)) =
            --ii * fermat_s(w / Cx(&4)) /\
            fermat_t((w - Cx(&1)) / Cx(&4)) = fermat_t(w / Cx(&4))) /\
           (fermat_s(w / (Cx(&4) * w + Cx(&1)) / Cx(&4)) =
            fermat_s(w / Cx(&4)) /\
            fermat_t(w / (Cx(&4) * w + Cx(&1)) / Cx(&4)) =
            --ii * fermat_t(w / Cx(&4))) /\
           (fermat_s(w / (Cx(&1) - Cx(&4) * w) / Cx(&4)) =
            fermat_s(w / Cx(&4)) /\
            fermat_t(w / (Cx(&1) - Cx(&4) * w) / Cx(&4)) =
            ii * fermat_t(w / Cx(&4)))`,
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `w / Cx(&4) IN upper_halfplane /\
    (w - Cx(&1)) / Cx(&4) IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_SUB; IM_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(&4) * w + Cx(&1) = Cx(&0)) /\ ~(Cx(&1) - Cx(&4) * w = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IM_CX; IM_ADD; IM_SUB; IM_MUL_CX; IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `w / Cx(&4)` FERMAT_THETA_QUARTER_SHIFT) THEN
    ASM_SIMP_TAC[CX_DIV; COMPLEX_FIELD
     `w / Cx(&4) + Cx(&1) / Cx(&4) = (w + Cx(&1)) / Cx(&4)`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `(w - Cx(&1)) / Cx(&4)` FERMAT_THETA_QUARTER_SHIFT) THEN
    ASM_REWRITE_TAC[CX_DIV; COMPLEX_FIELD
     `(w - Cx(&1)) / Cx(&4) + Cx(&1) / Cx(&4) = w / Cx(&4)`] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `w / Cx(&4)` FERMAT_THETA_LOWER_UNIPOTENT_INV) THEN
    ASM_SIMP_TAC[COMPLEX_FIELD
     `~(Cx(&4) * w + Cx(&1) = Cx(&0))
      ==> w / Cx(&4) / (Cx(&1) + Cx(&16) * w / Cx(&4)) =
          w / (Cx(&4) * w + Cx(&1)) / Cx(&4)`];
    MP_TAC(SPEC `w / Cx(&4)` FERMAT_THETA_LOWER_UNIPOTENT) THEN
    ASM_SIMP_TAC[COMPLEX_FIELD
     `~(Cx(&1) - Cx(&4) * w = Cx(&0))
      ==> w / Cx(&4) / (Cx(&1) - Cx(&16) * w / Cx(&4)) =
          w / (Cx(&1) - Cx(&4) * w) / Cx(&4)`]]);;

let FERMAT_THETA_GAMMA0_4_LEMMA_GEN = prove
 (`!g. g IN {ring_mat2 (&1) (&1) (&0) (&1),
             ring_mat2 (&1) (-- &1) (&0) (&1),
             ring_mat2 (&1) (&0) (&4) (&1),
             ring_mat2 (&1) (&0) (-- &4) (&1),
             ring_mat2 (-- &1) (&0) (&0) (-- &1)}
       ==> g IN congruence_subgroup_0 4 /\
           !w. w IN upper_halfplane
               ==> fermat_s(fractional_linear g w / Cx(&4)) =
                   complex_zpow ii (g$1$1 * g$1$2) *
                   fermat_s(w / Cx(&4)) /\
                   fermat_t(fractional_linear g w / Cx(&4)) =
                   complex_zpow ii (--((g$2$1 div &4) * g$2$2)) *
                   fermat_t(w / Cx(&4))`,
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; FRACTIONAL_LINEAR_NEG_1;
    IN_CONGRUENCE_SUBGROUP_0_MAT2; FRACTIONAL_LINEAR_MAT2; RING_MAT2_COMPONENT;
    int_of_num_th; int_neg_th; CX_NEG; GSYM INT_REM_EQ_0] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[COMPLEX_ZPOW_0; COMPLEX_ZPOW_1; COMPLEX_ZPOW_MINUS1; COMPLEX_INV_II;
    COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
    COMPLEX_DIV_1; GSYM complex_sub; COMPLEX_RING `--Cx(&4) * w + Cx(&1) =
    Cx(&1) - Cx(&4) * w`; FERMAT_THETA_GAMMA0_4_LEMMA_SHIFT]);;

let FERMAT_THETA_GAMMA0_4_LEMMA_MUL = prove
 (`!g h. (g IN congruence_subgroup_0 4 /\
          !w. w IN upper_halfplane
              ==> fermat_s(fractional_linear g w / Cx(&4)) =
                  complex_zpow ii (g$1$1 * g$1$2) *
                  fermat_s(w / Cx(&4)) /\
                  fermat_t(fractional_linear g w / Cx(&4)) =
                  complex_zpow ii (--((g$2$1 div &4) * g$2$2)) *
                  fermat_t(w / Cx(&4))) /\
         (h IN congruence_subgroup_0 4 /\
          !w. w IN upper_halfplane
              ==> fermat_s(fractional_linear h w / Cx(&4)) =
                  complex_zpow ii (h$1$1 * h$1$2) *
                  fermat_s(w / Cx(&4)) /\
                  fermat_t(fractional_linear h w / Cx(&4)) =
                  complex_zpow ii (--((h$2$1 div &4) * h$2$2)) *
                  fermat_t(w / Cx(&4)))
         ==> group_mul modular_group g h IN congruence_subgroup_0 4 /\
             !w. w IN upper_halfplane
                 ==> fermat_s
                      (fractional_linear (group_mul modular_group g h) w /
                       Cx(&4)) =
                     complex_zpow ii
                      ((group_mul modular_group g h)$1$1 *
                       (group_mul modular_group g h)$1$2) *
                     fermat_s(w / Cx(&4)) /\
                     fermat_t
                      (fractional_linear (group_mul modular_group g h) w /
                       Cx(&4)) =
                     complex_zpow ii
                      (--(((group_mul modular_group g h)$2$1 div &4) *
                          (group_mul modular_group g h)$2$2)) *
                     fermat_t(w / Cx(&4))`,
  ASM_SMT_TAC[IN_SUBGROUP_MUL; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
    CONGRUENCE_SUBGROUP_0_4_CHARACTERS; COMPLEX_ZPOW_II_CONG; COMPLEX_ZPOW_ADD;
    II_NZ; IN_MODULAR_GROUP; IN_CONGRUENCE_SUBGROUP_0;
    FRACTIONAL_LINEAR_MUL_POS; MODULAR_GROUP_MUL;
    FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The group Gamma_0(4) in the variable w = 4 z: the functions w |-> s(w/4)  *)
(* and w |-> t(w/4) transform by the two characters. The law holds for the   *)
(* generators T, the matrix with the rows (1,0) and (4,1), and -I and for    *)
(* their inverses, and the matrices for which it holds are closed under      *)
(* multiplication.                                                           *)
(* ------------------------------------------------------------------------- *)

let FERMAT_THETA_GAMMA0_4 = prove
 (`!g w. g IN congruence_subgroup_0 4 /\ w IN upper_halfplane
         ==> fermat_s(fractional_linear g w / Cx(&4)) =
             complex_zpow ii (g$1$1 * g$1$2) * fermat_s(w / Cx(&4)) /\
             fermat_t(fractional_linear g w / Cx(&4)) =
             complex_zpow ii (--((g$2$1 div &4) * g$2$2)) *
             fermat_t(w / Cx(&4))`,
  SUBGOAL_THEN
   `!g. g IN group_carrier(subgroup_generated modular_group
          {sl2_t, ring_mat2 (&1) (&0) (&4) (&1),
           ring_mat2 (-- &1) (&0) (&0) (-- &1)})
        ==> g IN congruence_subgroup_0 4 /\
            !w. w IN upper_halfplane
                ==> fermat_s(fractional_linear g w / Cx(&4)) =
                    complex_zpow ii (g$1$1 * g$1$2) *
                    fermat_s(w / Cx(&4)) /\
                    fermat_t(fractional_linear g w / Cx(&4)) =
                    complex_zpow ii (--((g$2$1 div &4) * g$2$2)) *
                    fermat_t(w / Cx(&4))`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[CONGRUENCE_SUBGROUP_0_4_GENERATED] THEN MESON_TAC[]] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT_LEFT THEN CONJ_TAC THENL
   [REWRITE_TAC[MODULAR_GROUP; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                FRACTIONAL_LINEAR_MAT2; RING_MAT2_COMPONENT; int_of_num_th;
                GSYM INT_REM_EQ_0] THEN
    ASM_SMT_TAC[COMPLEX_ZPOW_0; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
      COMPLEX_ADD_LID; COMPLEX_ADD_RID; COMPLEX_DIV_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2`; `y:int^2^2`] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC FERMAT_THETA_GAMMA0_4_LEMMA_MUL THEN
    ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FERMAT_THETA_GAMMA0_4_LEMMA_GEN THEN ASM_SMT_TAC[sl2_t;
    MODULAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The groups Gamma_0(16), Gamma_0(32) and Gamma_0(64). For g with the rows  *)
(* (a,b) and (c,d) in Gamma_0(16) the matrix A with the rows (a,4 b) and     *)
(* (c / 4,d) is in Gamma_0(4), and 4 (g z) = A (4 z); the exponents of A are *)
(* 4 a b and -(c / 16) d. For c = 32 k the factor of t is (-1)^(k d), and d  *)
(* is odd.                                                                   *)
(* ------------------------------------------------------------------------- *)

let FERMAT_THETA_GAMMA0_16 = prove
 (`!g z. g IN congruence_subgroup_0 16 /\ z IN upper_halfplane
         ==> fermat_s(fractional_linear g z) = fermat_s z /\
             fermat_t(fractional_linear g z) =
             complex_zpow ii (--((g$2$1 div &16) * g$2$2)) * fermat_t z`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `k:int` SUBST_ALL_TAC))
   ASSUME_TAC) THEN
  MP_TAC(SPECL [`ring_mat2 a (&4 * b) (&4 * k) d:int^2^2`; `Cx(&4) * z`]
    FERMAT_THETA_GAMMA0_4) THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[int_divides; IN_UPPER_HALFPLANE;
     IM_MUL_CX];
    ALL_TAC] THEN
  SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; ARITH_EQ] THEN
  SUBGOAL_THEN
   `fractional_linear (ring_mat2 a (&4 * b) (&4 * k) d) (Cx(&4) * z) /
    Cx(&4) =
    fractional_linear (ring_mat2 a b (&16 * k) d) z /\
    (Cx(&4) * z) / Cx(&4) = z`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MP_TAC(SPECL [`ring_mat2 a b (&16 * k) d:int^2^2`; `z:complex`]
      AUTOMORPHY_FACTOR_NONZERO) THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; GSYM IN_UPPER_HALFPLANE] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
                int_mul_th; int_of_num_th; CX_MUL] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN `complex_zpow ii (a * &4 * b) = complex_zpow ii (&0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC COMPLEX_ZPOW_II_CONG THEN
    REWRITE_TAC[int_congruent] THEN EXISTS_TAC `a * b:int` THEN
    INT_ARITH_TAC;
    REWRITE_TAC[COMPLEX_ZPOW_0; COMPLEX_MUL_LID]]);;

let FERMAT_THETA_GAMMA0_32 = prove
 (`!g z. g IN congruence_subgroup_0 32 /\ z IN upper_halfplane
         ==> fermat_s(fractional_linear g z) = fermat_s z /\
             fermat_t(fractional_linear g z) =
             (if &64 divides g$2$1 then fermat_t z else --fermat_t z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FERMAT_THETA_GAMMA0_16) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`32`; `16`] CONGRUENCE_SUBGROUP_0_SUBSET) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM SET_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `complex_zpow ii (--((g:int^2^2)$2$1 div &16 * g$2$2)) =
    if &64 divides g$2$1 then Cx(&1) else --Cx(&1)`
  SUBST1_TAC THENL
   [ALL_TAC; COND_CASES_TAC THEN CONV_TAC COMPLEX_RING] THEN
  UNDISCH_TAC `(g:int^2^2) IN congruence_subgroup_0 32` THEN
  SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC) THEN
  SIMP_TAC[INT_ARITH `&32 * k:int = &16 * &2 * k`; INT_DIV_MUL; INT_OF_NUM_EQ;
    ARITH_EQ; INT_ARITH `--((&2 * k) * d):int = &2 * --(k * d)`;
    GSYM COMPLEX_ZPOW_ZPOW; COMPLEX_ZPOW_2; GSYM COMPLEX_POW_2;
    COMPLEX_POW_II_2; COMPLEX_ZPOW_MINUS_ONE; INT_DIVIDES_RNEG;
    INT_2_DIVIDES_MUL] THEN
  SUBGOAL_THEN `~(&2 divides (d:int))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `a * d - b * &32 * k:int = &1` THEN
    DISCH_THEN(MP_TAC o AP_TERM `\x:int. &2 divides x`) THEN
    ASM_SMT_TAC[INT_2_DIVIDES_SUB; INT_2_DIVIDES_MUL; INT_REM_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&64 divides &16 * &2 * k <=> &2 divides (k:int)`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_divides] THEN ASM_SMT_TAC[];
    REWRITE_TAC[]]);;

let FERMAT_THETA_INVARIANT_32 = prove
 (`!g z. g IN congruence_subgroup_0 32 /\ z IN upper_halfplane
         ==> fermat_s(fractional_linear g z) = fermat_s z /\
             fermat_t(fractional_linear g z) pow 2 = fermat_t z pow 2`,
  ASM_SMT_TAC[FERMAT_THETA_GAMMA0_32; COMPLEX_POW_NEG]);;

let FERMAT_THETA_INVARIANT = prove
 (`!g z. g IN congruence_subgroup_0 64 /\ z IN upper_halfplane
         ==> fermat_s(fractional_linear g z) = fermat_s z /\
             fermat_t(fractional_linear g z) = fermat_t z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FERMAT_THETA_GAMMA0_32) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`64`; `32`] CONGRUENCE_SUBGROUP_0_SUBSET) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0]);;
