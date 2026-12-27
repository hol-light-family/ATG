(* ========================================================================= *)
(* Price widths of the scene (sections 11 and 12). Adding L to A, M, T       *)
(* increases the width by exactly the semiperimeter increment along AM       *)
(* (ABC_COST_SCENE_WIDTH_INCREMENT); the full width is bounded above by      *)
(* dist(A,T) + t^2 and the width of A, M, T below by dist(A,T) + t^2/10      *)
(* (the excess over AT is the partial bonus).                                *)
(*                                                                           *)
(*   ABC_COST_SCENE_WIDTH_INCREMENT      the increment                       *)
(*   ABC_COST_SCENE_WIDTH_EQ_PERIMETER   the full width is half of dist(A,L) *)
(*                                       + 1 + dist(M,T) + dist(A,T)         *)
(*   ABC_COST_SCENE_WIDTH_UPPER          the upper bound                     *)
(*   ABC_COST_SCENE_WIDTH_LOWER          the lower bound                     *)
(*                                                                           *)
(* Encoding (ABC/abc_cost_scene.ml, Tensor/tr_tensor_flat_geometry.ml).      *)
(* - The width is tr_tensor_flat_width; t is abc_cost_scene_height s.        *)
(* - ABC_COST_SCENE_SUPPORT_IDENTITY_LEMMA (h_LAMT + h_AM = h_TAM + h_LAM    *)
(*   for the support functions tr_tensor_flat_cap_support) and               *)
(*   ABC_COST_SCENE_WIDTH_IDENTITY_LEMMA are the lemmas for                  *)
(*   ABC_COST_SCENE_WIDTH_INCREMENT.                                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_scene.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_COST_SCENE_SUPPORT_IDENTITY_LEMMA = prove
 (`!s v. tr_tensor_flat_cap_support (abc_cost_scene_sites s) v +
         tr_tensor_flat_cap_support {abc_cost_scene_a s, abc_cost_scene_m s} v =
         tr_tensor_flat_cap_support
           {abc_cost_scene_a s, abc_cost_scene_m s, abc_cost_scene_t s} v +
         tr_tensor_flat_cap_support
           {abc_cost_scene_a s, abc_cost_scene_m s, abc_cost_scene_l s} v`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[abc_cost_scene_sites; TR_TENSOR_FLAT_CAP_INS;
    TR_TENSOR_FLAT_CAP_SUPPORT_ONE; FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY;
    abc_cost_scene_a; abc_cost_scene_l; abc_cost_scene_m; abc_cost_scene_t;
    abc_cost_scene_pt; DOT_2; VECTOR_2] THEN
  MP_TAC(SPEC_ALL ABC_COST_SCENE_GONE) THEN
  SPEC_TAC(`abc_cost_scene_g s`,`g:real`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `&0 <= (v:real^2)$1` THENL
   [UNDISCH_TAC `&0 <= (v:real^2)$1` THEN REAL_ARITH_TAC;
    MP_TAC(ISPECL [`g:real`; `--((v:real^2)$1)`] REAL_LE_MUL) THEN
    ASM_SMT_TAC[]]);;

let ABC_COST_SCENE_WIDTH_ADD_LEMMA = prove
 (`!s1 s2 s3 s4:real^2->bool.
        FINITE s1 /\ FINITE s2 /\ FINITE s3 /\ FINITE s4 /\
        (!v. tr_tensor_flat_cap_support s1 v + tr_tensor_flat_cap_support s2 v =
             tr_tensor_flat_cap_support s3 v + tr_tensor_flat_cap_support s4 v)
        ==> tr_tensor_flat_width s1 + tr_tensor_flat_width s2 =
            tr_tensor_flat_width s3 + tr_tensor_flat_width s4`,
  ASM_SIMP_TAC[TR_TENSOR_FLAT_CAP_WIDTH_EQ; GSYM REAL_ADD_LDISTRIB;
    GSYM OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_ADD;
    TR_TENSOR_FLAT_CAP_INTEGRABLE] THEN
  AP_TERM_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM]);;

let ABC_COST_SCENE_WIDTH_IDENTITY_LEMMA = prove
 (`!s. tr_tensor_flat_width (abc_cost_scene_sites s) +
       dist(abc_cost_scene_a s,abc_cost_scene_m s) =
       tr_tensor_flat_width
         {abc_cost_scene_a s, abc_cost_scene_m s, abc_cost_scene_t s} +
       tr_tensor_flat_width
         {abc_cost_scene_a s, abc_cost_scene_m s, abc_cost_scene_l s}`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_CAP_WIDTH_PAIR; ABC_COST_SCENE_WIDTH_ADD_LEMMA;
    ABC_COST_SCENE_SITES_FINITE; FINITE_INSERT; FINITE_EMPTY;
    ABC_COST_SCENE_SUPPORT_IDENTITY_LEMMA]);;

let ABC_COST_SCENE_WIDTH_INCREMENT = prove
 (`!s. tr_tensor_flat_width (abc_cost_scene_sites s) =
       tr_tensor_flat_width
         {abc_cost_scene_a s, abc_cost_scene_m s, abc_cost_scene_t s} +
       (dist(abc_cost_scene_a s,abc_cost_scene_l s) +
        dist(abc_cost_scene_m s,abc_cost_scene_l s) -
        dist(abc_cost_scene_a s,abc_cost_scene_m s)) / &2`,
  ASM_SMT_TAC[ABC_COST_SCENE_WIDTH_IDENTITY_LEMMA; TR_TENSOR_FLAT_CAP_WIDTH_TRIANGLE;
    tr_tensor_perim3; DIST_SYM]);;

let ABC_COST_SCENE_WIDTH_EQ_PERIMETER = prove
 (`!s. tr_tensor_flat_width (abc_cost_scene_sites s) =
       (dist(abc_cost_scene_a s,abc_cost_scene_l s) + &1 +
        dist(abc_cost_scene_m s,abc_cost_scene_t s) +
        dist(abc_cost_scene_a s,abc_cost_scene_t s)) / &2`,
  ASM_SMT_TAC[ABC_COST_SCENE_WIDTH_INCREMENT; TR_TENSOR_FLAT_CAP_WIDTH_TRIANGLE;
    tr_tensor_perim3; DIST_SYM; ABC_COST_SCENE_DIST_LM]);;

let ABC_COST_SCENE_WIDTH_UPPER = prove
 (`!s. tr_tensor_flat_width (abc_cost_scene_sites s) <=
       dist(abc_cost_scene_a s,abc_cost_scene_t s) +
       abc_cost_scene_height s pow 2`,
  REWRITE_TAC[ABC_COST_SCENE_WIDTH_EQ_PERIMETER] THEN
  ASM_SMT_TAC[ABC_COST_SCENE_DIST_AT; ABC_COST_SCENE_AL; ABC_COST_SCENE_MT_PRIME;
    ABC_COST_SCENE_MT; ABC_COST_SCENE_GONE; REAL_LE_LMUL]);;

let ABC_COST_SCENE_WIDTH_LOWER = prove
 (`!s. dist(abc_cost_scene_a s,abc_cost_scene_t s) +
       abc_cost_scene_height s pow 2 / &10 <=
       tr_tensor_flat_width
         {abc_cost_scene_a s, abc_cost_scene_m s, abc_cost_scene_t s}`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_CAP_WIDTH_TRIANGLE; tr_tensor_perim3; DIST_SYM;
    ABC_COST_SCENE_MT; ABC_COST_SCENE_AM; ABC_COST_SCENE_DIST_AT]);;
