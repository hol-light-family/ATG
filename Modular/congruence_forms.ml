(* ========================================================================= *)
(* Modular forms on the congruence subgroups Gamma_0(n), Gamma_1(n) and      *)
(* Gamma(n), and the diamond operators.                                      *)
(*                                                                           *)
(* The groups are congruence_subgroup_0 n, congruence_subgroup_1 n and       *)
(* principal_congruence_subgroup n (Library/sl2z.ml and                      *)
(* Modular/congruence.ml), and the forms on them are modular_forms k G and   *)
(* cusp_forms k G of Modular/modular_forms.ml, with the theory of            *)
(* Modular/subgroup_forms.ml for subgroups of finite index. Levels are       *)
(* natural numbers n; a statement holds for all n, including n = 0, unless   *)
(* it assumes ~(n = 0). One constant is defined:                             *)
(*                                                                           *)
(*   diamond_operator n k d f       the diamond operator <d> of level n in   *)
(*                                  weight k: the slash of f by a matrix of  *)
(*                                  Gamma_0(n) with the lower right entry    *)
(*                                  congruent to d mod n if d is coprime to  *)
(*                                  n, and the zero function otherwise       *)
(*                                                                           *)
(* Forms on the three families:                                              *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUPS_SUBSET,                              *)
(*   CUSP_FORMS_CONGRUENCE_SUBGROUPS_SUBSET:                                 *)
(*     forms on Gamma_0(n) are forms on Gamma_1(n), and these are forms on   *)
(*     Gamma(n).                                                             *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_QSERIES: on the upper half-plane a  *)
(*     form on Gamma_1(n) is the sum of its q-series in nome (&1).           *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_STURM: the Sturm bound: a form on   *)
(*     Gamma_0(n), n > 0, whose q-coefficients of index m with               *)
(*     12 m <= k [SL_2(Z) : Gamma_0(n)] are 0 vanishes on the upper          *)
(*     half-plane.                                                           *)
(*                                                                           *)
(* The diamond operators. Here f is a function that is invariant under       *)
(* Gamma_1(n) in weight k, and equations between functions hold on the       *)
(* upper half-plane:                                                         *)
(*   DIAMOND_OPERATOR, DIAMOND_OPERATOR_NOT_COPRIME: for d coprime to n the  *)
(*     operator <d> is the slash by one matrix g of Gamma_0(n) with          *)
(*     g$2$2 == d (mod n), for all weights and functions; otherwise it is 0. *)
(*   DIAMOND_OPERATOR_EQ: <d> respects equality on the upper half-plane (for *)
(*     all functions).                                                       *)
(*   DIAMOND_OPERATOR_MODULAR_FORMS, DIAMOND_OPERATOR_CUSP_FORMS: forms      *)
(*     (cusp forms) on Gamma_1(n) go to such forms.                          *)
(*   DIAMOND_OPERATOR_1, DIAMOND_OPERATOR_CONGRUENCE_SUBGROUP_0: <1> f = f;  *)
(*     and <d> f = f for d coprime to n if f is invariant under Gamma_0(n).  *)
(*                                                                           *)
(* Further facts:                                                            *)
(*   MODULAR_SLASH_CONGRUENCE_SUBGROUP_0_EQ: on a function that is invariant *)
(*     under Gamma_1(n) the slash by an element of Gamma_0(n) depends only   *)
(*     on the lower right entry mod n.                                       *)
(*   MODULAR_SLASH_INVARIANT_CONGRUENCE_SUBGROUP_0_4,                        *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_4: a function with the period 1     *)
(*     that is invariant under the slash by the matrix with the rows (1,0),  *)
(*     (4,1) and by -I is invariant under Gamma_0(4); a holomorphic          *)
(*     invariant function is a form for Gamma_0(4) iff it and its slashes by *)
(*     sl2_s and by the matrix with the rows (1,0), (2,1) are bounded at     *)
(*     +i oo.                                                                *)
(*                                                                           *)
(* Method. The diamond operator is defined with a choice of the matrix. On   *)
(* functions invariant under Gamma_1(n) the choice does not matter: two      *)
(* matrices of Gamma_0(n) with the same lower right entry mod n differ by    *)
(* an element of Gamma_1(n) on the left                                      *)
(* (CONGRUENCE_SUBGROUP_0_DIV_IN_CONGRUENCE_SUBGROUP_1). The statements      *)
(* about forms are instances of the general slash                            *)
(* MODULAR_SLASH_MODULAR_FORMS of Modular/subgroup_forms.ml, with the        *)
(* relation of Modular/congruence.ml that Gamma_0(n) normalizes Gamma_1(n).  *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 167 theorems of this file are kept. *)

needs "Modular/subgroup_forms.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/vectorspaces.ml";;
needs "Modular/congruence.ml";;
needs "100/dirichlet.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The diamond operator <d> of level n and weight k: the slash by a matrix   *)
(* of Gamma_0(n) with the lower right entry congruent to d mod n, and the    *)
(* zero operator if d is not coprime to n.                                   *)
(* ------------------------------------------------------------------------- *)

let diamond_operator = new_definition
 `diamond_operator n (k:int) d (f:complex->complex) =
        if coprime(d,n)
        then modular_slash k
               (@g. g IN congruence_subgroup_0 n /\ (g$2$2 == &d) (mod &n)) f
        else (\z. Cx(&0))`;;

(* ------------------------------------------------------------------------- *)
(* Inclusions of the spaces of forms on the three families, for one level.   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CONGRUENCE_SUBGROUPS_SUBSET = prove
 (`!k n. modular_forms k (congruence_subgroup_0 n) SUBSET
         modular_forms k (congruence_subgroup_1 n) /\
         modular_forms k (congruence_subgroup_1 n) SUBSET
         modular_forms k (principal_congruence_subgroup n)`,
  ASM_SMT_TAC[MODULAR_FORMS_MONO; CONGRUENCE_SUBGROUPS_SUBSET]);;

let CUSP_FORMS_CONGRUENCE_SUBGROUPS_SUBSET = prove
 (`!k n. cusp_forms k (congruence_subgroup_0 n) SUBSET
         cusp_forms k (congruence_subgroup_1 n) /\
         cusp_forms k (congruence_subgroup_1 n) SUBSET
         cusp_forms k (principal_congruence_subgroup n)`,
  ASM_SMT_TAC[CUSP_FORMS_MONO; CONGRUENCE_SUBGROUPS_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Expansions at +i oo: in nome (&1) for Gamma_1(n), which contains sl2_t.   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_QSERIES = prove
 (`!k n f.
        f IN modular_forms k (congruence_subgroup_1 n)
        ==> !z. z IN upper_halfplane
                ==> ((\m. qcoefficient (&1) f m * nome (&1) z pow m) sums f z)
                    (from 0)`,
  ASM_SMT_TAC[MODULAR_FORMS_QSERIES; SL2_T_IN_CONGRUENCE_SUBGROUP_1]);;

(* ------------------------------------------------------------------------- *)
(* The Sturm bound for Gamma_0(n), n > 0, in terms of the index of           *)
(* Gamma_0(n).                                                               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_STURM = prove
 (`!k n f.
        ~(n = 0) /\ f IN modular_forms k (congruence_subgroup_0 n) /\
        (!m. &12 * &m <=
             k * &(CARD(group_cosets modular_group (congruence_subgroup_0 n)))
             ==> qcoefficient (&1) f m = Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  ASM_SMT_TAC[MODULAR_FORMS_STURM; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
    FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0;
    SL2_T_IN_CONGRUENCE_SUBGROUP_0]);;

(* ------------------------------------------------------------------------- *)
(* The diamond operators. For d coprime to n the operator is the slash by    *)
(* one matrix g of Gamma_0(n) with g$2$2 == d (mod n), the same for all      *)
(* weights and functions.                                                    *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_OPERATOR = prove
 (`!n d. coprime(d,n)
         ==> ?g. g IN congruence_subgroup_0 n /\ (g$2$2 == &d) (mod &n) /\
                 !k f. diamond_operator n k d f = modular_slash k g f`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `@g. g IN congruence_subgroup_0 n /\ (g$2$2 == &d) (mod &n)` THEN
  ASM_SMT_TAC[diamond_operator; CONGRUENCE_SUBGROUP_0_COPRIME_EXISTS;
    num_coprime; INT_CONG_REFL]);;

let DIAMOND_OPERATOR_NOT_COPRIME = prove
 (`!n k d f. ~coprime(d,n) ==> diamond_operator n k d f = \z. Cx(&0)`,
  SIMP_TAC[diamond_operator]);;

(* ------------------------------------------------------------------------- *)
(* The operators respect equality on the upper half-plane.                   *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_OPERATOR_EQ = prove
 (`!n k d f f' z.
        (!w. w IN upper_halfplane ==> f' w = f w) /\ z IN upper_halfplane
        ==> diamond_operator n k d f' z = diamond_operator n k d f z`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[DIAMOND_OPERATOR_NOT_COPRIME;
    DIAMOND_OPERATOR; MODULAR_SLASH_EQ; IN_CONGRUENCE_SUBGROUP_0]);;

(* ------------------------------------------------------------------------- *)
(* They map forms and cusp forms on Gamma_1(n) to forms and cusp forms,      *)
(* since Gamma_0(n) normalizes Gamma_1(n).                                   *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_OPERATOR_MODULAR_FORMS = prove
 (`!n k d f.
        f IN modular_forms k (congruence_subgroup_1 n)
        ==> diamond_operator n k d f IN
            modular_forms k (congruence_subgroup_1 n)`,
  ASM_SMT_TAC[DIAMOND_OPERATOR_NOT_COPRIME; MODULAR_FORMS_0; DIAMOND_OPERATOR;
    MODULAR_SLASH_MODULAR_FORMS; SUBGROUP_OF_IMP_SUBSET;
    SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; IN_CONGRUENCE_SUBGROUP_0;
    IN_MODULAR_GROUP; CONGRUENCE_SUBGROUP_1_NORMALIZED]);;

let DIAMOND_OPERATOR_CUSP_FORMS = prove
 (`!n k d f.
        f IN cusp_forms k (congruence_subgroup_1 n)
        ==> diamond_operator n k d f IN
            cusp_forms k (congruence_subgroup_1 n)`,
  ASM_SMT_TAC[DIAMOND_OPERATOR_NOT_COPRIME; CUSP_FORMS_0; DIAMOND_OPERATOR;
    MODULAR_SLASH_CUSP_FORMS; SUBGROUP_OF_IMP_SUBSET;
    SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; IN_CONGRUENCE_SUBGROUP_0;
    IN_MODULAR_GROUP; CONGRUENCE_SUBGROUP_1_NORMALIZED]);;

(* ------------------------------------------------------------------------- *)
(* The operators on functions invariant under Gamma_1(n): <1> is the         *)
(* identity; and <d> is the identity on functions invariant under            *)
(* Gamma_0(n), for d coprime to n. All of this is on the upper half-plane.   *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_OPERATOR_1 = prove
 (`!n k f z.
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> diamond_operator n k 1 f z = f z`,
  ASM_SMT_TAC[DIAMOND_OPERATOR; COPRIME_1; IN_CONGRUENCE_SUBGROUP_1_ALT]);;

let DIAMOND_OPERATOR_CONGRUENCE_SUBGROUP_0 = prove
 (`!n k d f z.
        (!g w. g IN congruence_subgroup_0 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        coprime(d,n) /\ z IN upper_halfplane
        ==> diamond_operator n k d f z = f z`,
  ASM_SMT_TAC[DIAMOND_OPERATOR]);;

(* ------------------------------------------------------------------------- *)
(* A further fact about Gamma_1(n). On a function invariant under            *)
(* Gamma_1(n) the slash by an element of Gamma_0(n) depends only on the      *)
(* lower right entry mod n.                                                  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_CONGRUENCE_SUBGROUP_0_EQ = prove
 (`!n k f g h z.
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        g IN congruence_subgroup_0 n /\ h IN congruence_subgroup_0 n /\
        (g$2$2 == h$2$2) (mod &n) /\ z IN upper_halfplane
        ==> modular_slash k g f z = modular_slash k h f z`,
  ASM_SMT_TAC[MODULAR_SLASH_RIGHT_COSET; IN_CONGRUENCE_SUBGROUP_0;
    IN_RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
    group_div; CONGRUENCE_SUBGROUP_0_DIV_IN_CONGRUENCE_SUBGROUP_1]);;

(* ------------------------------------------------------------------------- *)
(* Forms on Gamma_0(4): a function with the period 1 that is invariant under *)
(* the slash by the matrix with the rows (1,0), (4,1) and by -I is invariant *)
(* under Gamma_0(4), and the conditions at the cusps are three conditions.   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_INVARIANT_CONGRUENCE_SUBGROUP_0_4 = prove
 (`!k f. (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
         (!z. z IN upper_halfplane
              ==> modular_slash k (ring_mat2 (&1) (&0) (&4) (&1)) f z = f z) /\
         (!z. z IN upper_halfplane
              ==> modular_slash k (ring_mat2 (-- &1) (&0) (&0) (-- &1)) f z =
                  f z)
         ==> !g z. g IN congruence_subgroup_0 4 /\ z IN upper_halfplane
                   ==> modular_slash k g f z = f z`,
  ASM_SMT_TAC[CONGRUENCE_SUBGROUP_0_4_GENERATED;
    MODULAR_SLASH_INVARIANT_SUBGROUP_GENERATED; MODULAR_SLASH_T]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_4 = prove
 (`!k f. f IN modular_forms k (congruence_subgroup_0 4) <=>
         f holomorphic_on upper_halfplane /\
         (!g z. g IN congruence_subgroup_0 4 /\ z IN upper_halfplane
                ==> modular_slash k g f z = f z) /\
         (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity) /\
         (?B. eventually (\z. norm(modular_slash k sl2_s f z) <= B)
                         at_im_posinfinity) /\
         (?B. eventually
               (\z. norm(modular_slash k (ring_mat2 (&1) (&0) (&2) (&1)) f z)
                    <= B)
               at_im_posinfinity)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_0 4`;
    `{group_id modular_group, sl2_s, ring_mat2 (&1) (&0) (&2) (&1)}`;
    `f:complex->complex`] MODULAR_FORMS_CUSP_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_ID;
       MODULAR_GROUP_GENERATORS; IN_MODULAR_GROUP_MAT2];
      ASM_SMT_TAC[CONGRUENCE_SUBGROUP_0_4_CUSPS; MODULAR_GROUP_TRANSLATION;
        RING_MAT2_COMPONENT]];
    ASM_SIMP_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; MODULAR_GROUP_ID;
      MODULAR_SLASH_ID]]);;
