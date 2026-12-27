(* ========================================================================= *)
(* Mask boxes: cardinality and boundary estimates. For the uniform measure   *)
(* on an integral box, an injection that rarely leaves the box can be        *)
(* realized, except on the rare set, by a permutation; if the displacement   *)
(* in each coordinate is small compared to the side length, the boundary     *)
(* estimate follows by a union bound over coordinates.                       *)
(* ABC_TRANSPORT_BOX_MATCH_LEFT and ABC_TRANSPORT_BOX_MATCH_RIGHT treat      *)
(* left and right multiplication by a fixed element whose dilation is close  *)
(* to the identity.                                                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Boxes are the sets abc_transport_box s B of                             *)
(*   ABC/abc_transport_box_spec.ml; dilations and bounds those of            *)
(*   ABC/abc_transport_box_dilation.ml. The coordinate of g at a root rt is  *)
(*   abc_decoder_entry g rt; ABC_TRANSPORT_BOX_ENTRY_VAL: the entry at a     *)
(*   root is an integer in [0, abc_transport_box_width B rt).                *)
(*   ABC_TRANSPORT_BOX_COORD_LT is stated for that entry.                    *)
(* - The matches are abc_transport_match on the index set                    *)
(*   abc_transport_box s B with the lists (\x. z x) (resp. x z; products     *)
(*   group_mul) and (\x. x).                                                 *)
(* - The logarithm of a cardinal is lib_rlog. The lemmas for the two         *)
(*   matches are ABC_TRANSPORT_BOX_BOUND_BOX,                                *)
(*   ABC_TRANSPORT_BOX_RARE_BOUNDARY (stated with tr_rare of                 *)
(*   Tensor/tr_agl_tile.ml) and ABC_TRANSPORT_BOX_MATCH_OF_DISPLACEMENT.     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_group.ml";;
needs "ABC/abc_transport_box_dilation.ml";;
needs "ABC/abc_transport_box_spec.ml";;
needs "ABC/abc_transport_match.ml";;
needs "Tensor/tr_agl_tile.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_TRANSPORT_BOX_ROOT_CARD_AUX = prove
 (`!s. CARD(abc_decoder_root s) <= (s + 1) EXP 2`,
  ASM_SMT_TAC[ABC_DECODER_ROOT_CARD_LE]);;

let ABC_TRANSPORT_BOX_CARD_CP_LE = prove
 (`!X (Z:K->num->bool) u.
        FINITE u
        ==> (!i. i IN u ==> FINITE(Z i) /\ &(CARD(Z i)) <= X) /\ &0 <= X
            ==> &(CARD(cartesian_product u Z)) <= X pow (CARD u)`,
  ASM_SMT_TAC[CARD_CARTESIAN_PRODUCT; REAL_OF_NUM_NPRODUCT; PRODUCT_CONST;
    PRODUCT_LE]);;

let ABC_TRANSPORT_BOX_CARD_EQ = prove
 (`!s L. CARD(abc_transport_box s L) =
         CARD(cartesian_product (abc_decoder_root s)
                (\rt. {k | k < abc_transport_box_width L rt}))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_BOX_EQUIV_COORD) THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abc_transport_box s L =
    IMAGE (\c. abc_decoder_g_of_entry integer_ring s (\rt. &(c rt)))
          (cartesian_product (abc_decoder_root s)
             (\rt. {k | k < abc_transport_box_width L rt}))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN
  REWRITE_TAC[FINITE_ABC_DECODER_ROOT; FINITE_NUMSEG_LT]);;

let ABC_TRANSPORT_BOX_CARD_BOUND = prove
 (`!s L d.
        abc_transport_box_aux_scales s L d
        ==> lib_rlog(&(CARD(abc_transport_box s L))) <= (&4 * &s pow 3) * L`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_TRANSPORT_BOX_AUX_SCALES_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_TRANSPORT_BOX_AUX_SCALES_L_ONE) THEN
  SUBGOAL_THEN `&0 < &(CARD(abc_transport_box s L))` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0; ABC_TRANSPORT_BOX_FINITE;
     ABC_TRANSPORT_BOX_ID];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `lib_rlog(exp((&4 * &s pow 3) * L))` THEN CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[LIB_RLOG_EXP; REAL_LE_REFL]] THEN
  MATCH_MP_TAC LIB_RLOG_MONO_LE THEN ASM_REWRITE_TAC[ABC_TRANSPORT_BOX_CARD_EQ]
    THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `exp(&1 + &s * L) pow (CARD(abc_decoder_root s))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] ABC_TRANSPORT_BOX_CARD_CP_LE) THEN
    REWRITE_TAC[FINITE_ABC_DECODER_ROOT; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
                REAL_EXP_POS_LE] THEN
    X_GEN_TAC `rt:num#num` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `exp(&1 + &(abc_decoder_root_step rt) * L)` THEN
    ASM_SMT_TAC[abc_transport_box_width; ABC_TRANSPORT_BOX_AUX_CEIL_EXP_LE;
      REAL_LE_MUL; REAL_EXP_MONO_LE; REAL_LE_LADD; REAL_LE_RMUL;
      ABC_DECODER_ROOT_STEP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_EXP_N; REAL_EXP_MONO_LE] THEN
  TRANS_TAC REAL_LE_TRANS `(&s + &1) pow 2 * (&1 + &s * L)` THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_OF_NUM_POW; REAL_OF_NUM_LE;
    ABC_TRANSPORT_BOX_ROOT_CARD_AUX; REAL_LE_MUL;
      ABC_TRANSPORT_BOX_AUX_BUDGET_CARD]);;

let ABC_TRANSPORT_BOX_ENTRY_VAL = prove
 (`!s B g rt.
        g IN abc_transport_box s B /\ rt IN abc_decoder_root s
        ==> &0 <= abc_decoder_entry g rt /\
            abc_decoder_entry g rt < &(abc_transport_box_width B rt)`,
  SIMP_TAC[abc_transport_box; IN_ELIM_THM]);;

let ABC_TRANSPORT_BOX_COORD_LT = prove
 (`!s B g rt.
        g IN abc_transport_box s B /\ rt IN abc_decoder_root s
        ==> real_of_int(abc_decoder_entry g rt) <
            exp(&(abc_decoder_root_step rt) * B)`,
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_ENTRY_VAL; INT_OF_NUM_OF_INT; int_of_num_th;
    ABC_TRANSPORT_BOX_WIDTH]);;

(* At the box scale or larger, the deviation from the identity is small by  *)
(* at least the scale difference.                                            *)

let ABC_TRANSPORT_BOX_BOUND_BOX_SUB = prove
 (`!s L B x.
        x IN abc_transport_box s L /\ L <= B
        ==> abc_transport_box_aux_bound s
              (rmatrix_sub real_ring {i | i < s + 1} {i | i < s + 1}
                 (abc_transport_box_aux_dil s B x)
                 (rmatrix_1 real_ring {i | i < s + 1}))
              (L - B)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_BOUND_DIL_SUB THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ABC_TRANSPORT_BOX_SUBSET; SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `rt:num#num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`s:num`; `L:real`; `x:num->num->int`; `rt:num#num`]
    ABC_TRANSPORT_BOX_ENTRY_VAL) THEN
  MP_TAC(SPECL [`s:num`; `L:real`; `x:num->num->int`; `rt:num#num`]
    ABC_TRANSPORT_BOX_COORD_LT) THEN
  ASM_REWRITE_TAC[int_le; int_lt; int_of_num_th] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `!a. &0 <= x /\ x < a /\ a <= b ==> abs x <= b`) THEN
  EXISTS_TAC `exp(&(abc_decoder_root_step rt) * L)` THEN
  ASM_REWRITE_TAC[REAL_EXP_MONO_LE; REAL_ARITH `a * L <= (L - B) + a * B <=> &0
    <= (a - &1) * (B - L)`] THEN
  ASM_SMT_TAC[REAL_LE_MUL; ABC_DECODER_ROOT_STEP_POS]);;

(* ------------------------------------------------------------------------- *)
(* Left and right multiplication by an element close to the identity.        *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_BOX_BOUND_BOX = prove
 (`!s B x.
        x IN abc_transport_box s B
        ==> abc_transport_box_aux_bound s (abc_transport_box_aux_dil s B x)
              (&0)`,
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_BOUND_OF_SUB; ABC_TRANSPORT_BOX_SUBSET;
    ABC_TRANSPORT_BOX_BOUND_BOX_SUB]);;

let ABC_TRANSPORT_BOX_FLOOR = prove
 (`!x. &0 <= x
       ==> &(minimal n. x < &(n + 1)) <= x /\
           x < &((minimal n. x < &(n + 1)) + 1)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\n:num. x < &(n + 1)` MINIMAL) THEN
  MP_TAC(SPEC `x:real` REAL_ARCH_SIMPLE) THEN ASM_SMT_TAC[SUB_ADD]);;

let ABC_TRANSPORT_BOX_RARE_CARD = prove
 (`!(x:A->bool) p n e.
        FINITE x /\ tr_rare x n p /\ e <= &n /\ &0 < e
        ==> &(CARD {y | y IN x /\ p y}) <= inv e * &(CARD x)`,
  REWRITE_TAC[tr_rare] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv e * (e * &(CARD {y:A | y IN x /\ p y}))` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ;
                 REAL_MUL_LID; REAL_LE_REFL];
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    ASM_SMT_TAC[REAL_OF_NUM_MUL; REAL_LE_RMUL]]);;

let ABC_TRANSPORT_BOX_DISPLACE_IN = prove
 (`!c (e1:int) m w.
        ~(c < m) /\ ~(w <= c + m) /\ abs(e1 - &c) < &(m + 1)
        ==> &0 <= e1 /\ e1 < &w`,
  ASM_SMT_TAC[]);;

let ABC_TRANSPORT_BOX_COORD_BIJ = prove
 (`!s L. BIJ (\g. RESTRICTION (abc_decoder_root s)
                   (\rt. num_of_int(abc_decoder_entry g rt)))
             (abc_transport_box s L)
             (cartesian_product (abc_decoder_root s)
                (\rt. {k | k < abc_transport_box_width L rt}))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!g. g IN abc_transport_box s L
        ==> RESTRICTION (abc_decoder_root s)
              (\rt. num_of_int(abc_decoder_entry g rt)) IN
            cartesian_product (abc_decoder_root s)
              (\rt. {k | k < abc_transport_box_width L rt})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; ABC_TRANSPORT_BOX_ENTRY_VAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[BIJ; INJ; SURJ] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g1:num->num->int`; `g2:num->num->int`] THEN
    STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_ENTRY_EXT THEN
    MAP_EVERY EXISTS_TAC [`integer_ring`; `s:num`] THEN
    ASM_SMT_TAC[ABC_TRANSPORT_BOX_SUBSET; RESTRICTION;
      ABC_TRANSPORT_BOX_ENTRY_VAL];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_EQUIV_COORD; BIJ; INJ;
    CARTESIAN_PRODUCT_EQ_MEMBERS; RESTRICTION; ABC_DECODER_ENTRY_OF_ENTRY]);;

let ABC_TRANSPORT_BOX_RARE_BOUNDARY = prove
 (`!s L d B.
        abc_transport_box_aux_scales s L d
        ==> tr_rare (abc_transport_box s B) (minimal n. exp(d / &2) <= &n)
              (\x. ?rt. rt IN abc_decoder_root s /\
                        (num_of_int(abc_decoder_entry x rt) <
                         (minimal n. exp(&s - d +
                            &(abc_decoder_root_step rt) * B) < &(n + 1)) \/
                         abc_transport_box_width B rt <=
                         num_of_int(abc_decoder_entry x rt) +
                         (minimal n. exp(&s - d +
                            &(abc_decoder_root_step rt) * B) < &(n + 1))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!rt. rt IN abc_decoder_root s
         ==> (((minimal n. exp(d / &2) <= &n) *
               CARD(abc_decoder_root s)) * 2) *
             (minimal n. exp(&s - d + &(abc_decoder_root_step rt) * B) <
                         &(n + 1)) <=
             abc_transport_box_width B rt`
  ASSUME_TAC THENL
   [X_GEN_TAC `rt:num#num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL] THEN
    TRANS_TAC REAL_LE_TRANS `exp(&(abc_decoder_root_step rt) * B)` THEN
    REWRITE_TAC[ABC_TRANSPORT_BOX_WIDTH] THEN
    TRANS_TAC REAL_LE_TRANS `((&(minimal n. exp(d / &2) <= &n) * (&s + &1) pow
      2) * &2) * exp(&s - d + &(abc_decoder_root_step rt) * B)` THEN
    ASM_SMT_TAC[REAL_LE_MUL2; REAL_OF_NUM_MUL; REAL_OF_NUM_POW; REAL_OF_NUM_LE;
      ABC_TRANSPORT_BOX_ROOT_CARD_AUX; ABC_TRANSPORT_BOX_FLOOR;
      REAL_EXP_POS_LE; ABC_TRANSPORT_BOX_AUX_SCALES_BOUNDARY_BUDGET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(cartesian_product (abc_decoder_root s)
             (\rt. {k | k < abc_transport_box_width B rt}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN
    REWRITE_TAC[FINITE_ABC_DECODER_ROOT; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_rare (cartesian_product (abc_decoder_root s)
               (\rt. {k | k < abc_transport_box_width B rt}))
            (minimal n. exp(d / &2) <= &n)
            (\f. ?rt. rt IN abc_decoder_root s /\
                      (f rt <
                       (minimal n. exp(&s - d +
                          &(abc_decoder_root_step rt) * B) < &(n + 1)) \/
                       abc_transport_box_width B rt <=
                       f rt +
                       (minimal n. exp(&s - d +
                          &(abc_decoder_root_step rt) * B) < &(n + 1))))`
  (MP_TAC o ISPECL
    [`abc_transport_box s B`;
     `\g. RESTRICTION (abc_decoder_root s)
            (\rt. num_of_int(abc_decoder_entry g rt))`] o
   MATCH_MP (ONCE_REWRITE_RULE[TAUT
    `a /\ b /\ c ==> d <=> b ==> a /\ c ==> d`] TR_RARE_EQUIV)) THENL
   [MATCH_MP_TAC TR_RARE_EXISTS THEN
    ASM_REWRITE_TAC[FINITE_ABC_DECODER_ROOT] THEN
    X_GEN_TAC `rt:num#num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`abc_decoder_root s`;
      `\rt. {k | k < abc_transport_box_width B rt}`; `rt:num#num`;
      `(minimal n. exp(d / &2) <= &n) * CARD(abc_decoder_root s)`;
      `\x. x < (minimal n. exp(&s - d +
                  &(abc_decoder_root_step rt) * B) < &(n + 1)) \/
           abc_transport_box_width B rt <=
           x + (minimal n. exp(&s - d +
                  &(abc_decoder_root_step rt) * B) < &(n + 1))`]
     TR_RARE_EVAL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FINITE_ABC_DECODER_ROOT; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC TR_RARE_FIN_BOUNDARY THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_COORD_BIJ; TR_RARE_MONO;
    ABC_TRANSPORT_BOX_FINITE; RESTRICTION]);;

let ABC_TRANSPORT_BOX_MATCH_OF_DISPLACEMENT = prove
 (`!s L d B f.
        abc_transport_box_aux_scales s L d /\
        (!x y. x IN abc_transport_box s B /\ y IN abc_transport_box s B /\
               f x = f y ==> x = y) /\
        (!x. x IN abc_transport_box s B
             ==> f x IN group_carrier(abc_decoder_g s integer_ring)) /\
        (!x. x IN abc_transport_box s B
             ==> abc_transport_box_aux_bound s
                   (rmatrix_sub real_ring {i | i < s + 1} {i | i < s + 1}
                      (abc_transport_box_aux_dil s B (f x))
                      (abc_transport_box_aux_dil s B x))
                   (&s - d))
        ==> abc_transport_match (abc_transport_box s B) f (\x. x)
              (exp(--(d / &2)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_TRANSPORT_MATCH_OF_PARTIAL THEN
  EXISTS_TAC
   `\x. ?rt. rt IN abc_decoder_root s /\
             (num_of_int(abc_decoder_entry x rt) <
              (minimal n. exp(&s - d +
                 &(abc_decoder_root_step rt) * B) < &(n + 1)) \/
              abc_transport_box_width B rt <=
              num_of_int(abc_decoder_entry x rt) +
              (minimal n. exp(&s - d +
                 &(abc_decoder_root_step rt) * B) < &(n + 1)))` THEN
  ASM_REWRITE_TAC[ABC_TRANSPORT_BOX_FINITE] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_EXP_NEG] THEN
    MATCH_MP_TAC ABC_TRANSPORT_BOX_RARE_CARD THEN
    EXISTS_TAC `minimal n. exp(d / &2) <= &n` THEN
    ASM_SMT_TAC[ABC_TRANSPORT_BOX_FINITE; ABC_TRANSPORT_BOX_RARE_BOUNDARY;
      REAL_EXP_POS_LT; ABC_TRANSPORT_BOX_AUX_CEIL; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `x:num->num->int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[NOT_EXISTS_THM; DE_MORGAN_THM] THEN DISCH_TAC THEN
  EXISTS_TAC `(f:(num->num->int)->(num->num->int)) x` THEN
  ASM_SIMP_TAC[abc_transport_box; IN_ELIM_THM] THEN
  X_GEN_TAC `rt:num#num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`s:num`; `B:real`; `x:num->num->int`; `rt:num#num`]
    ABC_TRANSPORT_BOX_ENTRY_VAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_DISPLACE_IN THEN
  EXISTS_TAC `num_of_int(abc_decoder_entry x rt)` THEN
  EXISTS_TAC `minimal n. exp(&s - d + &(abc_decoder_root_step rt) * B) <
                         &(n + 1)` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `rt:num#num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT; int_lt; int_abs_th;
    int_of_num_th] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `exp((&s - d) + &(abc_decoder_root_step rt) * B)` THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[ABC_TRANSPORT_BOX_AUX_BOUND_ROOT_SUB];
    ASM_SMT_TAC[ABC_TRANSPORT_BOX_FLOOR]]);;

let ABC_TRANSPORT_BOX_MATCH_LEFT = prove
 (`!s L d B z.
        abc_transport_box_aux_scales s L d /\
        z IN group_carrier(abc_decoder_g s integer_ring) /\
        abc_transport_box_aux_bound s
          (rmatrix_sub real_ring {i | i < s + 1} {i | i < s + 1}
             (abc_transport_box_aux_dil s B z)
             (rmatrix_1 real_ring {i | i < s + 1}))
          (--d)
        ==> abc_transport_match (abc_transport_box s B)
              (\x. group_mul (abc_decoder_g s integer_ring) z x) (\x. x)
              (exp(--(d / &2)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_MATCH_OF_DISPLACEMENT THEN
  EXISTS_TAC `L:real` THEN
  ASM_SIMP_TAC[GROUP_MUL; ABC_ASSEMBLY_ASSEMBLE_BOX_IN; FINITE_NUMSEG_LT;
    ABC_TRANSPORT_BOX_AUX_DIL_MUL; ABC_TRANSPORT_BOX_AUX_SUB_ONE_MUL;
    ABC_TRANSPORT_BOX_AUX_DIL_RMATRIX] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[GROUP_MUL_LCANCEL; ABC_ASSEMBLY_ASSEMBLE_BOX_IN];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC ABC_TRANSPORT_BOX_AUX_BOUND_MONO `(&s + --d) + &0` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_BOUND_MUL THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_BOX_BOUND_BOX]);;

let ABC_TRANSPORT_BOX_MATCH_RIGHT = prove
 (`!s L d B z.
        abc_transport_box_aux_scales s L d /\
        z IN group_carrier(abc_decoder_g s integer_ring) /\
        abc_transport_box_aux_bound s
          (rmatrix_sub real_ring {i | i < s + 1} {i | i < s + 1}
             (abc_transport_box_aux_dil s B z)
             (rmatrix_1 real_ring {i | i < s + 1}))
          (--d)
        ==> abc_transport_match (abc_transport_box s B)
              (\x. group_mul (abc_decoder_g s integer_ring) x z) (\x. x)
              (exp(--(d / &2)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_MATCH_OF_DISPLACEMENT THEN
  EXISTS_TAC `L:real` THEN
  ASM_SIMP_TAC[GROUP_MUL; ABC_ASSEMBLY_ASSEMBLE_BOX_IN; FINITE_NUMSEG_LT;
    ABC_TRANSPORT_BOX_AUX_DIL_MUL; ABC_TRANSPORT_BOX_AUX_SUB_ONE_MUL;
    ABC_TRANSPORT_BOX_AUX_DIL_RMATRIX] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[GROUP_MUL_RCANCEL; ABC_ASSEMBLY_ASSEMBLE_BOX_IN];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC ABC_TRANSPORT_BOX_AUX_BOUND_MONO `(&s + &0) + --d` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_BOUND_MUL THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_BOX_BOUND_BOX]);;
