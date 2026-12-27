(* ========================================================================= *)
(* The quotient probe beal_pc_probe_push L si X Y P f of a probe P on X      *)
(* along additive maps f i : X i -> Y i (meant for surjective f): what a     *)
(* world has of it, its adjunction with the pull, its cap along an exact     *)
(* sequence Z -> X -> Y. The file is above the interface of the probe        *)
(* calculus: it uses the constants beal_pc_... and the laws BEAL_PC_...      *)
(* only.                                                                     *)
(*                                                                           *)
(* The theorems: BEAL_PC_WORLD_HAS_POST_TAP_SEQ, _HAS_POST_TAP,              *)
(* _HAS_POST_PUSH, _HAS_PUSH; BEAL_PC_PROBE_LE_PUSH_IFF,                     *)
(* _PULL_LE_IFF_LE_PUSH, _TAP_LE_PUSH, _PULL_PUSH_LE, _PULL_PUSH_EXACT,      *)
(* _CAP_PUSH, _PUSH_EQ_OF_EXACT.                                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The series is L:beal_series with beal_pc_series L; X, Y, Z are          *)
(*   families of finite abelian groups X:I->(idx)group with beal_pc_groups   *)
(*   (a probe on X carries it: BEAL_PC_PROBE_GROUPS); a probe on X is        *)
(*   P:beal_probe with beal_pc_probe L si X P; that the world W has x of P   *)
(*   is beal_pc_world_has W P x (that is P W x); the order of probes is      *)
(*   beal_pc_probe_le P Q.                                                   *)
(* - The additive maps are f:I->idx->idx with                                *)
(*   !i. group_homomorphism (X i,Y i) (f i); the maps g of                   *)
(*   BEAL_PC_WORLD_HAS_POST_TAP_SEQ and _HAS_POST_TAP are ANY maps           *)
(*   X i -> Y i: g:I->idx->idx with the typing                               *)
(*   !i c. c IN group_carrier (X i) ==> g i c IN group_carrier (Y i) at      *)
(*   every index (a probe is normalized at every index; the uses apply       *)
(*   BEAL_PC_WORLD_HAS_POST_TAP to an inverse map chosen with values in the  *)
(*   carrier and to a power map).                                            *)
(* - That f i is surjective and that the sequence of g i and f i is exact    *)
(*   are relative to the carriers and hold at every index:                   *)
(*     !i c. c IN group_carrier (Y i)                                        *)
(*           ==> ?b. b IN group_carrier (X i) /\ f i b = c                   *)
(*     !i b. b IN group_carrier (X i)                                        *)
(*           ==> (f i b = group_id (Y i) <=>                                 *)
(*                ?c. c IN group_carrier (Z i) /\ g i c = b)                 *)
(* - beal_pc_probe_push is a definition from the constants of the probe      *)
(*   calculus with the series, the sector and the two families as explicit   *)
(*   arguments (beal_pc_probe_push L si X Y P f, P on X, the result on Y,    *)
(*   as beal_pc_probe_transfer L si X Y Q f P): the transfer of P along f    *)
(*   into the tap on Y at the heights t, where t is chosen by @ among the    *)
(*   heights with P below the tap at the heights t ON X. Such heights        *)
(*   exist by BEAL_PC_PROBE_EXISTS_LE_TAP_SEQ, and                           *)
(*   BEAL_PC_PROBE_PUSH_TRANSFER is the definition with the choice replaced  *)
(*   by an existential: every proof uses the definition through it. No       *)
(*   statement depends on which heights are chosen.                          *)
(* - The equation (\i w. f i (x i w)) = y of BEAL_PC_WORLD_HAS_PUSH is an    *)
(*   equation of functions I->beal_pc_samples->idx: it holds at ALL indices  *)
(*   and samples (the preimage is built pointwise).                          *)
(* - cap and len are sequences I->real up to beal_asym_eq (FST L).           *)
(*                                                                           *)
(* Side hypotheses, law by law.                                              *)
(* - BEAL_PC_WORLD_HAS_POST_TAP_SEQ, _HAS_POST_TAP, _HAS_POST_PUSH: the      *)
(*   hypothesis beal_pc_world_has W .. x gives the world and the typing of   *)
(*   x (a tap on X is a probe when beal_pc_groups X); the typing of the      *)
(*   maps gives the typing of the value of the normalized conclusion. No     *)
(*   world hypothesis.                                                       *)
(* - BEAL_PC_WORLD_HAS_PUSH: both sides imply the world and the typing of y  *)
(*   (the left side is a probe on Y; the right side has P W x and y = f o x  *)
(*   with f into the carriers), so neither is a hypothesis.                  *)
(* - BEAL_PC_PROBE_LE_PUSH_IFF: the quantifier is !W x; the hypothesis       *)
(*   beal_pc_world_has W P x makes W a world and x typed.                    *)
(* - The equations BEAL_PC_PROBE_PULL_PUSH_EXACT, _PUSH_EQ_OF_EXACT are      *)
(*   equations of predicates between probes on the same family (both sides   *)
(*   normalized under the hypotheses).                                       *)
(*                                                                           *)
(* Further statements.                                                       *)
(*   BEAL_PC_PROBE_PUSH            the push is a probe on Y                  *)
(*   BEAL_PC_PROBE_PUSH_TRANSFER   the definition without the choice         *)
(*   BEAL_PC_PUSH_HAS_NORMAL       beal_pc_world_has W P x gives the world   *)
(*                                 and the typing of x (BEAL_PC_PROBE_NORMAL *)
(*                                 in terms of beal_pc_world_has; a lemma of *)
(*                                 the proofs)                               *)
(*   BEAL_PC_PUSH_SUB_ADD_CANCEL, BEAL_PC_PUSH_SUB_SUB_CANCEL                *)
(*                                 (x - y) + y = x in a group and            *)
(*                                 x - (x - y) = y in an abelian group       *)
(*                                 (used at the values in                    *)
(*                                 BEAL_PC_PROBE_PULL_PUSH_EXACT)            *)
(*                                                                           *)
(* Proofs. All statements are proved from the laws of the probe calculus     *)
(* only: BEAL_PC_WORLD_HAS_TAP_SEQ, _HAS_TRANSFER, _HAS_PULL, _HAS_ZERO,     *)
(* _HAS_ADD, _HAS_SUB, _HAS_MONO, _TYPED_MAP, _AT_SEQ_MAP,                   *)
(* BEAL_PC_PROBE_EXISTS_LE_TAP_SEQ (for the choice), _TAP_LE_PULL,           *)
(* _PULL_TAP, _CAP_PULL_OF_SURJECTIVE, _LEN_TRANSFER, _DEFECT_TAP_RIGHT,     *)
(* _EQ_OF_LEN, the typing statements BEAL_PC_PROBE_TAP_SEQ, _TAP, _PULL and  *)
(* _TRANSFER, and BEAL_PC_PROBE_NORMAL. The                                  *)
(* equations between values hold at every index and sample (the values are   *)
(* typed everywhere), so the values are EQUAL and no congruence of           *)
(* beal_pc_world_has is needed. Inverse maps are the @ over the preimages    *)
(* in the carrier (where a point need not have a preimage, with the group    *)
(* identity as the default, so that the map is typed at every point of the   *)
(* carrier).                                                                 *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_reading_laws.ml (the loader of the three *)
(* parts of the laws of the probe calculus; through it                       *)
(* Beal/beal_probe_calculus_definitions.ml).                                 *)
(* Used in Beal/beal_jets_project.ml, Beal/beal_jets_witt_view.ml,           *)
(* Beal/beal_profile_product_frobenius.ml (BEAL_PC_WORLD_HAS_PUSH,           *)
(* BEAL_PC_PROBE_TAP_LE_PUSH, _PULL_PUSH_LE, _PUSH_EQ_OF_EXACT,              *)
(* BEAL_PC_WORLD_HAS_POST_TAP).                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the proofs.                                                     *)
(* ------------------------------------------------------------------------- *)

(* A probe holds only at worlds of the series and at typed values (the       *)
(* normalization BEAL_PC_PROBE_NORMAL in terms of beal_pc_world_has)         *)
let BEAL_PC_PUSH_HAS_NORMAL = prove
 (`!(L:beal_series) si X P W x.
        beal_pc_probe L si X P /\ beal_pc_world_has W P x
        ==> beal_pc_world L W /\ beal_pc_val (\i. group_carrier (X i)) x`,
  REWRITE_TAC[beal_pc_world_has] THEN MESON_TAC[BEAL_PC_PROBE_NORMAL]);;

(* (x - y) + y = x and x - (x - y) = y in the groups of the values           *)
let BEAL_PC_PUSH_SUB_ADD_CANCEL = prove
 (`!(G:C group) x y.
        x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_mul G x (group_inv G y)) y = x`,
  SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RID]);;

let BEAL_PC_PUSH_SUB_SUB_CANCEL = prove
 (`!(G:C group) x y.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G x (group_inv G (group_mul G x (group_inv G y))) = y`,
  SIMP_TAC[beal_pci_probe_lattice_group_lemma]);;

(* ------------------------------------------------------------------------- *)
(* Values under a map: taps are kept by ANY map of the values.               *)
(* ------------------------------------------------------------------------- *)

(* g is any family of maps X i -> Y i *)
let BEAL_PC_WORLD_HAS_POST_TAP_SEQ = prove
 (`!(L:beal_series) W si X Y s x g.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_groups Y /\
        beal_pc_world_has W (beal_pc_probe_tap_seq L si X s) x /\
        (!i c. c IN group_carrier (X i) ==> g i c IN group_carrier (Y i))
        ==> beal_pc_world_has W (beal_pc_probe_tap_seq L si Y s)
                                (\i w. g i (x i w))`,
  ASM_SMT_TAC[BEAL_PC_PUSH_HAS_NORMAL; BEAL_PC_PROBE_TAP_SEQ; beal_pc_val;
    BEAL_PC_WORLD_HAS_TAP_SEQ; BEAL_PC_WORLD_TYPED_MAP;
    BEAL_PC_WORLD_AT_SEQ_MAP]);;

let BEAL_PC_WORLD_HAS_POST_TAP = prove
 (`!(L:beal_series) W si X Y a x g.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_groups Y /\
        beal_pc_world_has W (beal_pc_probe_tap L si X a) x /\
        (!i c. c IN group_carrier (X i) ==> g i c IN group_carrier (Y i))
        ==> beal_pc_world_has W (beal_pc_probe_tap L si Y a)
                                (\i w. g i (x i w))`,
  ASM_SMT_TAC[beal_pc_probe_tap; BEAL_PC_WORLD_HAS_POST_TAP_SEQ]);;

(* ------------------------------------------------------------------------- *)
(* The quotient probe.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The push of a probe P on X along f, a probe on Y: the transfer of P       *)
(* along f into a tap that lies above P; the heights of the tap are chosen   *)
(* by @                                                                      *)
let beal_pc_probe_push = new_definition
 `beal_pc_probe_push (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                     (Y:I->(idx)group) (P:beal_probe) (f:I->idx->idx) =
    beal_pc_probe_transfer L si X Y
      (beal_pc_probe_tap_seq L si Y
         (\i. beal_cone_up
               ((@t:I->real.
                    beal_pc_probe_le P
                      (beal_pc_probe_tap_seq L si X
                         (\i. beal_cone_up (t i)))) i)))
      f P`;;

(* The definition without the choice: the push is the transfer into the tap  *)
(* at some heights t that bound P on X                                       *)
let BEAL_PC_PROBE_PUSH_TRANSFER = prove
 (`!(L:beal_series) si X Y P f.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> ?t:I->real.
              beal_pc_probe_le P
                (beal_pc_probe_tap_seq L si X (\i. beal_cone_up (t i))) /\
              beal_pc_probe_push L si X Y P f =
              beal_pc_probe_transfer L si X Y
                (beal_pc_probe_tap_seq L si Y (\i. beal_cone_up (t i))) f P`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `@t:I->real. beal_pc_probe_le P
        (beal_pc_probe_tap_seq (L:beal_series) si X
           (\i. beal_cone_up (t i)))` THEN
  REWRITE_TAC[beal_pc_probe_push] THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC BEAL_PC_PROBE_EXISTS_LE_TAP_SEQ THEN ASM_REWRITE_TAC[]);;

(* The push is a probe on Y *)
let BEAL_PC_PROBE_PUSH = prove
 (`!(L:beal_series) si X Y P f.
        beal_pc_series L /\ beal_pc_probe L si X P /\ beal_pc_groups Y /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pc_probe L si Y (beal_pc_probe_push L si X Y P f)`,
  ASM_SMT_TAC[beal_pc_probe_push; BEAL_PC_PROBE_TRANSFER;
    BEAL_PC_PROBE_TAP_SEQ]);;

let BEAL_PC_WORLD_HAS_POST_PUSH = prove
 (`!(L:beal_series) W si X Y P f x.
        beal_pc_series L /\ beal_pc_probe L si X P /\ beal_pc_groups Y /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_world_has W P x
        ==> beal_pc_world_has W (beal_pc_probe_push L si X Y P f)
                                (\i w. f i (x i w))`,
  REPEAT STRIP_TAC THEN
  BEAL_PC_NORMAL_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_PC_PROBE_PUSH_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:I->real`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `beal_pc_val (\i. group_carrier ((Y:I->(idx)group) i))
                (\i w. (f:I->idx->idx) i ((x:beal_val) i w))`
  ASSUME_TAC THENL
   [BEAL_PC_TYPING_LAWS_TAC[GROUP_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  BEAL_PC_SIMP_TAC[BEAL_PC_WORLD_HAS_TRANSFER] THEN
  EXISTS_TAC `x:beal_val` THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  SUBGOAL_THEN
   `beal_pc_val_sub (Y:I->(idx)group)
      (\(i:I) (w:beal_pc_samples). (f:I->idx->idx) i ((x:beal_val) i w))
      (\i w. f i (x i w)) = beal_pc_val_zero Y`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[beal_pc_val_sub; beal_pc_val_zero; GROUP_MUL_RINV];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_ZERO; BEAL_PC_PROBE_TAP_SEQ]);;

(* f i is surjective: onto the carrier, at every index *)
let BEAL_PC_WORLD_HAS_PUSH = prove
 (`!(L:beal_series) W si X Y P f y.
        beal_pc_series L /\ beal_pc_probe L si X P /\ beal_pc_groups Y /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i c. c IN group_carrier (Y i)
               ==> ?b. b IN group_carrier (X i) /\ f i b = c)
        ==> (beal_pc_world_has W (beal_pc_probe_push L si X Y P f) y <=>
             ?x. beal_pc_world_has W P x /\ (\i w. f i (x i w)) = y)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[BEAL_PC_WORLD_HAS_POST_PUSH]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_PROBE_GROUPS) THEN
  MP_TAC(SPEC_ALL BEAL_PC_PROBE_PUSH_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:I->real`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  DISCH_TAC THEN
  BEAL_PC_CONTEXT_TAC[] THEN BEAL_PC_NORMAL_TAC[] THEN
  UNDISCH_TAC
   `beal_pc_world_has W
      (beal_pc_probe_transfer (L:beal_series) si X Y
         (beal_pc_probe_tap_seq L si Y (\i. beal_cone_up (t i))) f P) y` THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TRANSFER] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:beal_val` STRIP_ASSUME_TAC) THEN
  BEAL_PC_NORMAL_TAC[] THEN
  ABBREV_TAC
   `ginv = \(i:I) (c:idx).
              @b. b IN group_carrier ((X:I->(idx)group) i) /\
                  (f:I->idx->idx) i b = c` THEN
  SUBGOAL_THEN
   `!i c. c IN group_carrier ((Y:I->(idx)group) i)
          ==> (ginv:I->idx->idx) i c IN group_carrier ((X:I->(idx)group) i) /\
              (f:I->idx->idx) i (ginv i c) = c`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `d:beal_val = beal_pc_val_sub (Y:I->(idx)group) y
                   (\i w. (f:I->idx->idx) i ((x:beal_val) i w))` THEN
  SUBGOAL_THEN
   `(!i w. (f:I->idx->idx) i ((x:beal_val) i w) IN
           group_carrier ((Y:I->(idx)group) i)) /\
    (!i w. (y:beal_val) i w IN group_carrier (Y i)) /\
    (!i w. (x:beal_val) i w IN group_carrier ((X:I->(idx)group) i))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [beal_pc_val; group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i w. (d:beal_val) i w IN group_carrier ((Y:I->(idx)group) i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_val_sub; GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_world_has W P
      (\(i:I) (w:beal_pc_samples). (ginv:I->idx->idx) i ((d:beal_val) i w))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_MONO; BEAL_PC_WORLD_HAS_POST_TAP_SEQ];
    ALL_TAC] THEN
  EXISTS_TAC
   `beal_pc_val_add (X:I->(idx)group)
      (\(i:I) (w:beal_pc_samples). (ginv:I->idx->idx) i ((d:beal_val) i w))
      x` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; beal_pc_val_add] THEN
  ASM_SMT_TAC[group_homomorphism; beal_pc_val_sub; GROUP_MUL_ASSOC; GROUP_INV;
    GROUP_MUL_LINV; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The laws of the push.                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_PROBE_LE_PUSH_IFF = prove
 (`!(L:beal_series) si X Y P Q f.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i c. c IN group_carrier (Y i)
               ==> ?b. b IN group_carrier (X i) /\ f i b = c)
        ==> (beal_pc_probe_le Q (beal_pc_probe_push L si X Y P f) <=>
             !W x. beal_pc_world_has W P x
                   ==> beal_pc_world_has W Q (\i w. f i (x i w)))`,
  ASM_SMT_TAC[BEAL_PC_PROBE_GROUPS; BEAL_PC_PROBE_LE_IFF;
    BEAL_PC_WORLD_HAS_PUSH]);;

let BEAL_PC_PROBE_PULL_LE_IFF_LE_PUSH = prove
 (`!(L:beal_series) si X Y P Q f a.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i c. c IN group_carrier (Y i)
               ==> ?b. b IN group_carrier (X i) /\ f i b = c) /\
        beal_pc_probe_le (beal_pc_probe_tap L si X a) P
        ==> (beal_pc_probe_le (beal_pc_probe_pull L si X Y Q a f) P <=>
             beal_pc_probe_le Q (beal_pc_probe_push L si X Y P f))`,
  ASM_SMT_TAC[BEAL_PC_PROBE_GROUPS; BEAL_PC_PROBE_LE_PUSH_IFF;
    BEAL_PC_PROBE_LE_IFF; BEAL_PC_WORLD_HAS_PULL]);;

let BEAL_PC_PROBE_TAP_LE_PUSH = prove
 (`!(L:beal_series) si X Y P f a.
        beal_pc_series L /\ beal_pc_probe L si X P /\ beal_pc_groups Y /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i c. c IN group_carrier (Y i)
               ==> ?b. b IN group_carrier (X i) /\ f i b = c) /\
        beal_pc_probe_le (beal_pc_probe_tap L si X a) P
        ==> beal_pc_probe_le (beal_pc_probe_tap L si Y a)
                             (beal_pc_probe_push L si X Y P f)`,
  ASM_SMT_TAC[BEAL_PC_PROBE_GROUPS; BEAL_PC_PROBE_PULL_LE_IFF_LE_PUSH;
    BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_PULL_TAP]);;

let BEAL_PC_PROBE_PULL_PUSH_LE = prove
 (`!(L:beal_series) si X Y P f a.
        beal_pc_series L /\ beal_pc_probe L si X P /\ beal_pc_groups Y /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i c. c IN group_carrier (Y i)
               ==> ?b. b IN group_carrier (X i) /\ f i b = c) /\
        beal_pc_probe_le (beal_pc_probe_tap L si X a) P
        ==> beal_pc_probe_le
              (beal_pc_probe_pull L si X Y
                 (beal_pc_probe_push L si X Y P f) a f) P`,
  ASM_SMT_TAC[BEAL_PC_PROBE_PULL_LE_IFF_LE_PUSH; BEAL_PC_PROBE_PUSH;
    BEAL_PC_PROBE_LE_REFL]);;

(* g i : Z i -> X i are additive, with the sequence Z i -> X i -> Y i exact  *)
(* at X i; the right side is the transfer of the tap on Z into P along g     *)
let BEAL_PC_PROBE_PULL_PUSH_EXACT = prove
 (`!(L:beal_series) si X Y Z P f g a.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_pc_groups Y /\ beal_pc_groups Z /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i. group_homomorphism (Z i,X i) (g i)) /\
        (!i c. c IN group_carrier (Y i)
               ==> ?b. b IN group_carrier (X i) /\ f i b = c) /\
        (!i b. b IN group_carrier (X i)
               ==> (f i b = group_id (Y i) <=>
                    ?c. c IN group_carrier (Z i) /\ g i c = b)) /\
        beal_pc_probe_le (beal_pc_probe_tap L si X a) P
        ==> beal_pc_probe_pull L si X Y
              (beal_pc_probe_push L si X Y P f) a f =
            beal_pc_probe_transfer L si Z X P g (beal_pc_probe_tap L si Z a)`,
  REPEAT STRIP_TAC THEN
  BEAL_PC_CONTEXT_TAC[BEAL_PC_PROBE_PUSH] THEN
  SUBGOAL_THEN
   `(!i c. c IN group_carrier ((X:I->(idx)group) i)
           ==> (f:I->idx->idx) i c IN group_carrier ((Y:I->(idx)group) i)) /\
    (!i c. c IN group_carrier ((Z:I->(idx)group) i)
           ==> (g:I->idx->idx) i c IN group_carrier (X i)) /\
    (!i c. c IN group_carrier (Z i) ==> f i (g i c) = group_id (Y i)) /\
    (!i c d. c IN group_carrier (X i) /\ d IN group_carrier (X i)
             ==> f i (group_mul (X i) c d) =
                 group_mul (Y i) (f i c) (f i d)) /\
    (!i c. c IN group_carrier (X i)
           ==> f i (group_inv (X i) c) = group_inv (Y i) (f i c)) /\
    (!i. abelian_group (X i))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [group_homomorphism; SUBSET; FORALL_IN_IMAGE; beal_pc_groups]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_ANTISYM THEN CONJ_TAC THEN
  REWRITE_TAC[BEAL_PC_PROBE_LE_IFF] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THENL
   [BEAL_PC_NORMAL_TAC[] THEN
    UNDISCH_TAC
     `beal_pc_world_has W
        (beal_pc_probe_transfer (L:beal_series) si Z X P g
           (beal_pc_probe_tap L si Z a)) x` THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TRANSFER] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:beal_val` STRIP_ASSUME_TAC) THEN
    BEAL_PC_NORMAL_TAC[] THEN
    SUBGOAL_THEN
     `(!i w. (x:beal_val) i w IN group_carrier ((X:I->(idx)group) i)) /\
      (!i w. (z:beal_val) i w IN group_carrier ((Z:I->(idx)group) i)) /\
      (!i w. (g:I->idx->idx) i (z i w) IN group_carrier (X i))`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `x = beal_pc_val_add (X:I->(idx)group)
              (beal_pc_val_sub X x
                 (\i (w:beal_pc_samples). (g:I->idx->idx) i ((z:beal_val) i w)))
              (\i w. g i (z i w))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[FUN_EQ_THM; beal_pc_val_add; beal_pc_val_sub;
          BEAL_PC_PUSH_SUB_ADD_CANCEL];
        ALL_TAC] THEN
      MATCH_MP_TAC BEAL_PC_WORLD_HAS_ADD THEN
      MAP_EVERY EXISTS_TAC [`L:beal_series`; `si:beal_sector`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_MONO];
        MATCH_MP_TAC BEAL_PC_WORLD_HAS_POST_TAP THEN
        EXISTS_TAC `Z:I->(idx)group` THEN ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PUSH] THEN
      EXISTS_TAC
       `beal_pc_val_sub (X:I->(idx)group) x
          (\i (w:beal_pc_samples). (g:I->idx->idx) i ((z:beal_val) i w))` THEN
      ASM_SIMP_TAC[beal_pc_val_sub; GROUP_INV; GROUP_INV_ID;
        GROUP_MUL_RID]];
    BEAL_PC_NORMAL_TAC[] THEN
    UNDISCH_TAC
     `beal_pc_world_has W
        (beal_pc_probe_pull (L:beal_series) si X Y
           (beal_pc_probe_push L si X Y P f) a f) x` THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL; BEAL_PC_WORLD_HAS_PUSH] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:beal_val` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN
    BEAL_PC_NORMAL_TAC[] THEN
    SUBGOAL_THEN
     `(!i w. (x:beal_val) i w IN group_carrier ((X:I->(idx)group) i)) /\
      (!i w. (b:beal_val) i w IN group_carrier (X i))`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `d:beal_val = beal_pc_val_sub (X:I->(idx)group) x b` THEN
    ABBREV_TAC
     `ginv = \(i:I) (c:idx).
                if ?e. e IN group_carrier ((Z:I->(idx)group) i) /\
                       (g:I->idx->idx) i e = c
                then @e. e IN group_carrier (Z i) /\ g i e = c
                else group_id (Z i)` THEN
    SUBGOAL_THEN
     `(!i c. (ginv:I->idx->idx) i c IN group_carrier ((Z:I->(idx)group) i)) /\
      (!i w. (g:I->idx->idx) i (ginv i ((d:beal_val) i w)) = d i w)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "ginv" THEN ASM_SMT_TAC[GROUP_ID; beal_pc_val_sub; GROUP_MUL;
        GROUP_INV; GROUP_MUL_RINV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TRANSFER] THEN
    EXISTS_TAC
     `\(i:I) (w:beal_pc_samples). (ginv:I->idx->idx) i ((d:beal_val) i w)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PC_WORLD_HAS_POST_TAP THEN
      EXISTS_TAC `X:I->(idx)group` THEN ASM_SMT_TAC[BEAL_PC_WORLD_HAS_SUB;
        BEAL_PC_WORLD_HAS_MONO];
      SUBGOAL_THEN
       `beal_pc_val_sub (X:I->(idx)group) x
          (\(i:I) (w:beal_pc_samples).
              (g:I->idx->idx) i ((ginv:I->idx->idx) i ((d:beal_val) i w))) = b`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "d" THEN
        REWRITE_TAC[FUN_EQ_THM; beal_pc_val_sub] THEN
        ASM_SIMP_TAC[BEAL_PC_PUSH_SUB_SUB_CANCEL];
        ASM_REWRITE_TAC[]]]]);;

let BEAL_PC_PROBE_CAP_PUSH = prove
 (`!(L:beal_series) si X Y Z P f g a.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_pc_groups Y /\ beal_pc_groups Z /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i. group_homomorphism (Z i,X i) (g i)) /\
        (!i c. c IN group_carrier (Y i)
               ==> ?b. b IN group_carrier (X i) /\ f i b = c) /\
        (!i b. b IN group_carrier (X i)
               ==> (f i b = group_id (Y i) <=>
                    ?c. c IN group_carrier (Z i) /\ g i c = b)) /\
        beal_pc_probe_le (beal_pc_probe_tap L si X a) P
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_cap L si Y (beal_pc_probe_push L si X Y P f) a)
              (\i. beal_pc_probe_cap L si X P a i -
                   beal_pc_probe_cap L si Z
                     (beal_pc_probe_pull L si Z X P a g) a i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PC_PROBE_GROUPS) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`; `Y:I->(idx)group`;
    `beal_pc_probe_push (L:beal_series) si X Y P f`; `f:I->idx->idx`;
    `a:real^2`] BEAL_PC_PROBE_CAP_PULL_OF_SURJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_PC_PROBE_PUSH;
      BEAL_PC_PROBE_TAP_LE_PUSH];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PC_PROBE_PULL_PUSH_EXACT) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Z:I->(idx)group`; `X:I->(idx)group`;
    `P:beal_probe`; `beal_pc_probe_tap (L:beal_series) si Z a`;
    `g:I->idx->idx`; `a:real^2`] BEAL_PC_PROBE_LEN_TRANSFER) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_LE_REFL] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Z:I->(idx)group`;
    `beal_pc_probe_pull (L:beal_series) si Z X P a g`; `a:real^2`]
   BEAL_PC_PROBE_DEFECT_TAP_RIGHT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_TAP_LE_PULL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pc_probe_cap] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_PROBE_PUSH_EQ_OF_EXACT = prove
 (`!(L:beal_series) si X Y Z P Q f g a.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si Y Q /\
        beal_pc_groups Z /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i. group_homomorphism (Z i,X i) (g i)) /\
        (!i c. c IN group_carrier (Y i)
               ==> ?b. b IN group_carrier (X i) /\ f i b = c) /\
        (!i b. b IN group_carrier (X i)
               ==> (f i b = group_id (Y i) <=>
                    ?c. c IN group_carrier (Z i) /\ g i c = b)) /\
        beal_pc_probe_le (beal_pc_probe_tap L si X a) P /\
        beal_pc_probe_le (beal_pc_probe_pull L si X Y Q a f) P /\
        beal_asym_eq (FST L)
          (beal_pc_probe_cap L si X P a)
          (\i. beal_pc_probe_cap L si Y Q a i +
               beal_pc_probe_cap L si Z
                 (beal_pc_probe_pull L si Z X P a g) a i)
        ==> beal_pc_probe_push L si X Y P f = Q`,
  REPEAT STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC BEAL_PC_PROBE_EQ_OF_LEN THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_PUSH; BEAL_PC_PROBE_GROUPS] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_PULL_LE_IFF_LE_PUSH];
    MP_TAC(SPEC_ALL BEAL_PC_PROBE_CAP_PUSH) THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_GROUPS] THEN
    UNDISCH_TAC
     `beal_asym_eq (FST(L:beal_series))
        (beal_pc_probe_cap L si X P a)
        (\i. beal_pc_probe_cap L si Y Q a i +
             beal_pc_probe_cap L si Z
               (beal_pc_probe_pull L si Z X P a g) a i)` THEN
    REWRITE_TAC[beal_pc_probe_cap] THEN
    REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]]);;

type_invention_error := false;;
