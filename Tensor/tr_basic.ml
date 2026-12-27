(* ========================================================================= *)
(* The field of the algebraic numbers, and the universal index type of the   *)
(* tensor foundation: all tensor formats are finite subsets of one           *)
(* recursive type.                                                           *)
(*                                                                           *)
(* The algebraic numbers. The algebraic closure of Q inside C is             *)
(* algebraic_numbers of ANT/algebraic_numbers.ml, a subfield of complex_ring *)
(* of type :complex ring; no new constant is introduced, so all the theorems *)
(* of that file apply directly. TR_BASIC_QBAR collects the facts: it is a    *)
(* field, algebraic over Q, algebraically closed, of characteristic 0.       *)
(*                                                                           *)
(* The universal index type. Tensors are arrays over arbitrary finite index  *)
(* types, and many statements quantify over such types. HOL cannot quantify  *)
(* over types inside terms, so every tensor format is a finite subset of the *)
(* one recursive type                                                        *)
(*                                                                           *)
(*     idx = Ixn num | Ixc complex | Ixl (idx list)                          *)
(*                                                                           *)
(* with the following codes:                                                 *)
(*                                                                           *)
(*   ixpair x y, ixfst p, ixsnd p, ixprod X Y   pairs, the format X x Y      *)
(*   ixfun J g, ixapp J x i, ixpi J A           dependent functions on a     *)
(*                                              finite index set J of any    *)
(*                                              type, with the value at i    *)
(*                                              in A i                       *)
(*   ixpow X n = ixpi (i < n) (X)               functions from the numbers   *)
(*                                              below n to X                 *)
(*   ixinl x, ixinr y, ixsum X Y, ixcase f g    the disjoint sum of X and Y, *)
(*                                              definition by cases          *)
(*   ixsome x, ixnone, ixoption X               X with one more element      *)
(*   ixsigma J B                                pairs of a in J and b in B a *)
(*   ixunit                                     the format with one          *)
(*                                              element ixunit               *)
(*   Ixn n, ixnums n                            naturals, the numbers < n    *)
(*   ixint i, ixreal r, Ixc z                   integers, reals, complex     *)
(*                                                                           *)
(* A function on a finite index set J is coded by the list of its values     *)
(* along the fixed enumeration list_of_set J; users never see the order:     *)
(* they build codes with ixfun and evaluate them with ixapp                  *)
(* (TR_BASIC_IXAPP_IXFUN, TR_BASIC_IXFUN_IXAPP, TR_BASIC_IXFUN_EQ). Codes of *)
(* different families may coincide (for example ixunit = ixnone = ixfun of   *)
(* the empty index set); a format uses one family, so this is harmless.      *)
(* Destructors are total but only meaningful on codes (ixfst of a non-pair,  *)
(* ixapp outside the index set and so on are unspecified). Index sets J of   *)
(* ixfun, ixapp and ixpi must be FINITE for the lemmas to apply.             *)
(*                                                                           *)
(* Theorems are named TR_BASIC_ followed by the code lemma, in the style of  *)
(* the library (IN_, FORALL_IN_, EXISTS_IN_, FINITE_, CARD_).                *)
(*                                                                           *)
(* Arithmetic priority: num (prioritize_num).                                *)
(* ========================================================================= *)
(* Pruned for this repository: 100 of 110 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "ANT/algebraic_numbers.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The algebraic numbers: algebraic_numbers.                                 *)
(* ------------------------------------------------------------------------- *)

let TR_BASIC_QBAR = prove
 (`field algebraic_numbers /\
   algebraic_extension
     (subfield_generated complex_ring {},algebraic_numbers) I /\
   algebraically_closed_field algebraic_numbers /\
   ring_char algebraic_numbers = 0`,
  REWRITE_TAC[FIELD_ALGEBRAIC_NUMBERS; ALGEBRAIC_NUMBERS_CLOSURE;
              RING_CHAR_ALGEBRAIC_NUMBERS]);;

(* ------------------------------------------------------------------------- *)
(* The index type.                                                           *)
(* ------------------------------------------------------------------------- *)

let TR_BASIC_IDX_INDUCT,TR_BASIC_IDX_RECURSION = define_type
  "idx = Ixn num | Ixc complex | Ixl (idx list)";;

let TR_BASIC_IDX_INJ = injectivity "idx";;

let ixlist = define
 `(!n. ixlist (Ixn n) = []) /\
  (!z. ixlist (Ixc z) = []) /\
  (!l. ixlist (Ixl l) = l)`;;

let ixunit = new_definition
 `ixunit = Ixl []`;;

(* ------------------------------------------------------------------------- *)
(* Pairs.                                                                    *)
(* ------------------------------------------------------------------------- *)

let ixpair = new_definition
 `ixpair (x:idx) (y:idx) = Ixl [x; y]`;;

let ixfst = new_definition
 `ixfst (p:idx) = EL 0 (ixlist p)`;;

let ixsnd = new_definition
 `ixsnd (p:idx) = EL 1 (ixlist p)`;;

let ixprod = new_definition
 `ixprod (X:idx->bool) (Y:idx->bool) = {ixpair x y | x IN X /\ y IN Y}`;;

let TR_BASIC_IXPAIR = prove
 (`(!x y. ixfst (ixpair x y) = x) /\
   (!x y. ixsnd (ixpair x y) = y) /\
   (!x y x' y'. ixpair x y = ixpair x' y' <=> x = x' /\ y = y')`,
  REWRITE_TAC[ixpair; ixfst; ixsnd; ixlist; EL; HD; TL; ONE;
              TR_BASIC_IDX_INJ]);;

let TR_BASIC_IN_IXPROD = prove
 (`!X Y a. a IN ixprod X Y <=> ?x y. x IN X /\ y IN Y /\ a = ixpair x y`,
  REWRITE_TAC[ixprod; IN_ELIM_THM] THEN MESON_TAC[]);;

let TR_BASIC_IXPAIR_IN_IXPROD = prove
 (`!X Y x y. ixpair x y IN ixprod X Y <=> x IN X /\ y IN Y`,
  REWRITE_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR] THEN MESON_TAC[]);;

let TR_BASIC_IXPROD_FST_SND = prove
 (`!X Y a. a IN ixprod X Y
           ==> ixfst a IN X /\ ixsnd a IN Y /\ ixpair (ixfst a) (ixsnd a) = a`,
  ASM_SMT_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR]);;

let TR_BASIC_FORALL_IN_IXPROD = prove
 (`!X Y P. (!a. a IN ixprod X Y ==> P a) <=>
           (!x y. x IN X /\ y IN Y ==> P (ixpair x y))`,
  REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN MESON_TAC[]);;

let TR_BASIC_EXISTS_IN_IXPROD = prove
 (`!X Y P. (?a. a IN ixprod X Y /\ P a) <=>
           (?x y. x IN X /\ y IN Y /\ P (ixpair x y))`,
  REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN MESON_TAC[]);;

let TR_BASIC_IXPROD_EQ_EMPTY = prove
 (`!X Y. ixprod X Y = {} <=> X = {} \/ Y = {}`,
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; TR_BASIC_IN_IXPROD] THEN
  MESON_TAC[]);;

let TR_BASIC_IXPROD_IMAGE = prove
 (`!X Y. ixprod X Y = IMAGE (\(x,y). ixpair x y) (X CROSS Y)`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS;
              TR_BASIC_IN_IXPROD] THEN
  MESON_TAC[]);;

let TR_BASIC_FINITE_IXPROD = prove
 (`!X Y. FINITE X /\ FINITE Y ==> FINITE (ixprod X Y)`,
  SIMP_TAC[TR_BASIC_IXPROD_IMAGE; FINITE_IMAGE; FINITE_CROSS]);;

let TR_BASIC_CARD_IXPROD = prove
 (`!X Y. FINITE X /\ FINITE Y ==> CARD (ixprod X Y) = CARD X * CARD Y`,
  ASM_SIMP_TAC[TR_BASIC_IXPROD_IMAGE; CARD_IMAGE_INJ; FINITE_CROSS; CARD_CROSS;
    FORALL_PAIR_THM; TR_BASIC_IXPAIR]);;

(* ------------------------------------------------------------------------- *)
(* Dependent functions on a finite index set J (of any type).                *)
(* ------------------------------------------------------------------------- *)

let ixfun = new_definition
 `ixfun (J:B->bool) (g:B->idx) = Ixl (MAP g (list_of_set J))`;;

let ixapp = new_definition
 `ixapp (J:B->bool) (x:idx) (i:B) = ASSOC i (ZIP (list_of_set J) (ixlist x))`;;

let ixpi = new_definition
 `ixpi (J:B->bool) (A:B->idx->bool) =
    {x | ?g. (!i. i IN J ==> g i IN A i) /\ x = ixfun J g}`;;

let TR_BASIC_ASSOC_ZIP_MAP = prove
 (`!l (g:B->idx) i. MEM i l ==> ASSOC i (ZIP l (MAP g l)) = g i`,
  LIST_INDUCT_TAC THEN ASM_SMT_TAC[MEM; MAP; ZIP; ASSOC]);;

let TR_BASIC_IXAPP_IXFUN = prove
 (`!J (g:B->idx) i. FINITE J /\ i IN J ==> ixapp J (ixfun J g) i = g i`,
  ASM_SMT_TAC[ixapp; ixfun; ixlist; TR_BASIC_ASSOC_ZIP_MAP; MEM_LIST_OF_SET]);;

let TR_BASIC_IXFUN_EQ = prove
 (`!J (f:B->idx) g. FINITE J
                    ==> (ixfun J f = ixfun J g <=> !i. i IN J ==> f i = g i)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[TR_BASIC_IXAPP_IXFUN];
    DISCH_TAC THEN REWRITE_TAC[ixfun; TR_BASIC_IDX_INJ] THEN
    ASM_SMT_TAC[MAP_EQ; ALL_MEM; MEM_LIST_OF_SET]]);;

let TR_BASIC_IN_IXPI = prove
 (`!J A x. x IN ixpi J A <=>
           ?g:B->idx. (!i. i IN J ==> g i IN A i) /\ x = ixfun J g`,
  REWRITE_TAC[ixpi; IN_ELIM_THM]);;

let TR_BASIC_IXFUN_IN_IXPI = prove
 (`!J A (g:B->idx).
        FINITE J ==> (ixfun J g IN ixpi J A <=> !i. i IN J ==> g i IN A i)`,
  ASM_SMT_TAC[TR_BASIC_IN_IXPI; TR_BASIC_IXFUN_EQ]);;

let TR_BASIC_IXAPP_IN_IXPI = prove
 (`!J A x (i:B). FINITE J /\ x IN ixpi J A /\ i IN J ==> ixapp J x i IN A i`,
  ASM_SMT_TAC[TR_BASIC_IN_IXPI; TR_BASIC_IXAPP_IXFUN]);;

let TR_BASIC_IXFUN_IXAPP = prove
 (`!J A x. FINITE J /\ x IN ixpi (J:B->bool) A ==> ixfun J (ixapp J x) = x`,
  ASM_SMT_TAC[TR_BASIC_IN_IXPI; TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN]);;

let TR_BASIC_IXPI_EXT = prove
 (`!J A A' x y.
        FINITE J /\ x IN ixpi (J:B->bool) A /\ y IN ixpi J A' /\
        (!i. i IN J ==> ixapp J x i = ixapp J y i)
        ==> x = y`,
  ASM_SMT_TAC[TR_BASIC_IN_IXPI; TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN]);;

let TR_BASIC_FORALL_IN_IXPI = prove
 (`!J A P. (!x. x IN ixpi (J:B->bool) A ==> P x) <=>
           (!g. (!i. i IN J ==> g i IN A i) ==> P (ixfun J g))`,
  REWRITE_TAC[TR_BASIC_IN_IXPI] THEN MESON_TAC[]);;

let TR_BASIC_EXISTS_IN_IXPI = prove
 (`!J A P. (?x. x IN ixpi (J:B->bool) A /\ P x) <=>
           (?g. (!i. i IN J ==> g i IN A i) /\ P (ixfun J g))`,
  REWRITE_TAC[TR_BASIC_IN_IXPI] THEN MESON_TAC[]);;

let TR_BASIC_IXPI_EMPTY = prove
 (`(!g:B->idx. ixfun {} g = ixunit) /\
   (!A:B->idx->bool. ixpi {} A = {ixunit})`,
  ASM_SMT_TAC[ixfun; ixunit; LIST_OF_SET_EMPTY; MAP; TR_BASIC_IN_IXPI]);;

let TR_BASIC_IXPI_EQ_EMPTY = prove
 (`!J A. ixpi (J:B->bool) A = {} <=> ?i. i IN J /\ A i = {}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; TR_BASIC_IN_IXPI] THEN
  ASM_SMT_TAC[]);;

let TR_BASIC_IXPI_MONO = prove
 (`!J A A'. (!i. i IN J ==> A i SUBSET A' i)
            ==> ixpi (J:B->bool) A SUBSET ixpi J A'`,
  REWRITE_TAC[SUBSET; TR_BASIC_IN_IXPI] THEN MESON_TAC[]);;

let TR_BASIC_IXPI_EQ = prove
 (`!J A A'. (!i. i IN J ==> A i = A' i) ==> ixpi (J:B->bool) A = ixpi J A'`,
  SIMP_TAC[GSYM SUBSET_ANTISYM_EQ; TR_BASIC_IXPI_MONO]);;

let TR_BASIC_CARD_CARTESIAN_PRODUCT = prove
 (`!k (s:K->A->bool).
        FINITE k /\ (!i. i IN k ==> FINITE(s i))
        ==> FINITE(cartesian_product k s) /\
            CARD(cartesian_product k s) = nproduct k (\i. CARD(s i))`,
  SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; CARD_CARTESIAN_PRODUCT]);;

let TR_BASIC_IXPI_IMAGE = prove
 (`!J A. FINITE J ==> ixpi (J:B->bool) A = IMAGE (ixfun J) (cartesian_product J A)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; TR_BASIC_IN_IXPI; IN_CARTESIAN_PRODUCT] THEN
  ASM_SMT_TAC[TR_BASIC_IXFUN_EQ; RESTRICTION; IN; RESTRICTION_IN_EXTENSIONAL]);;

let TR_BASIC_FINITE_IXPI = prove
 (`!J A. FINITE J /\ (!i. i IN J ==> FINITE (A i))
         ==> FINITE (ixpi (J:B->bool) A)`,
  SIMP_TAC[TR_BASIC_IXPI_IMAGE; FINITE_IMAGE; TR_BASIC_CARD_CARTESIAN_PRODUCT]);;

let TR_BASIC_CARD_IXPI = prove
 (`!J A. FINITE J /\ (!i. i IN J ==> FINITE (A i))
         ==> CARD (ixpi (J:B->bool) A) = nproduct J (\i. CARD (A i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXPI_IMAGE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
  ASM_SIMP_TAC[TR_BASIC_CARD_CARTESIAN_PRODUCT] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; TR_BASIC_IXFUN_EQ; EXTENSIONAL;
               IN_ELIM_THM; FUN_EQ_THM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Powers: functions from the numbers below n to X.                          *)
(* ------------------------------------------------------------------------- *)

let ixpow = new_definition
 `ixpow (X:idx->bool) n = ixpi {i | i < n} (\i:num. X)`;;

let TR_BASIC_FINITE_IXPOW = prove
 (`!X n. FINITE X ==> FINITE (ixpow X n)`,
  SIMP_TAC[ixpow; TR_BASIC_FINITE_IXPI; FINITE_NUMSEG_LT]);;

let TR_BASIC_CARD_IXPOW = prove
 (`!X n. FINITE X ==> CARD (ixpow X n) = CARD X EXP n`,
  SIMP_TAC[ixpow; TR_BASIC_CARD_IXPI; FINITE_NUMSEG_LT; NPRODUCT_CONST;
           CARD_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* Sums, options, sigma types.                                               *)
(* ------------------------------------------------------------------------- *)

let ixinl = new_definition
 `ixinl (x:idx) = Ixl [Ixn 0; x]`;;

let ixinr = new_definition
 `ixinr (y:idx) = Ixl [Ixn 1; y]`;;

let ixsum = new_definition
 `ixsum (X:idx->bool) (Y:idx->bool) = IMAGE ixinl X UNION IMAGE ixinr Y`;;

let TR_BASIC_IXSUM_INJ = prove
 (`(!x x'. ixinl x = ixinl x' <=> x = x') /\
   (!y y'. ixinr y = ixinr y' <=> y = y') /\
   (!x y. ~(ixinl x = ixinr y))`,
  REWRITE_TAC[ixinl; ixinr; TR_BASIC_IDX_INJ] THEN ARITH_TAC);;

let TR_BASIC_IN_IXSUM = prove
 (`!X Y a. a IN ixsum X Y <=>
           (?x. x IN X /\ a = ixinl x) \/ (?y. y IN Y /\ a = ixinr y)`,
  REWRITE_TAC[ixsum; IN_UNION; IN_IMAGE] THEN MESON_TAC[]);;

let TR_BASIC_IXINL_IN_IXSUM = prove
 (`(!X Y x. ixinl x IN ixsum X Y <=> x IN X) /\
   (!X Y y. ixinr y IN ixsum X Y <=> y IN Y)`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IXSUM_INJ] THEN MESON_TAC[]);;

let TR_BASIC_FINITE_IXSUM = prove
 (`!X Y. FINITE X /\ FINITE Y ==> FINITE (ixsum X Y)`,
  SIMP_TAC[ixsum; FINITE_UNION; FINITE_IMAGE]);;

let TR_BASIC_CARD_IXSUM = prove
 (`!X Y. FINITE X /\ FINITE Y ==> CARD (ixsum X Y) = CARD X + CARD Y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ixsum] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
  ASM_SMT_TAC[FINITE_IMAGE; IN_IMAGE; TR_BASIC_IXSUM_INJ; CARD_IMAGE_INJ]);;

let ixcase = new_definition
 `ixcase (f:idx->A) (g:idx->A) (a:idx) =
    if EL 0 (ixlist a) = Ixn 0 then f (EL 1 (ixlist a)) else g (EL 1 (ixlist a))`;;

let TR_BASIC_IXCASE = prove
 (`(!f g x. ixcase (f:idx->A) g (ixinl x) = f x) /\
   (!f g y. ixcase (f:idx->A) g (ixinr y) = g y)`,
  REWRITE_TAC[ixcase; ixinl; ixinr; ixlist; EL; HD; TL; ONE;
              TR_BASIC_IDX_INJ; NOT_SUC]);;

let ixsome = new_definition
 `ixsome (x:idx) = Ixl [x]`;;

let ixnone = new_definition
 `ixnone = Ixl []`;;

let ixoption = new_definition
 `ixoption (X:idx->bool) = ixnone INSERT IMAGE ixsome X`;;

let TR_BASIC_IXOPTION_INJ = prove
 (`(!x x'. ixsome x = ixsome x' <=> x = x') /\ (!x. ~(ixsome x = ixnone))`,
  REWRITE_TAC[ixsome; ixnone; TR_BASIC_IDX_INJ; CONS_11; NOT_CONS_NIL]);;

let TR_BASIC_FINITE_IXOPTION = prove
 (`!X. FINITE X ==> FINITE (ixoption X)`,
  SIMP_TAC[ixoption; FINITE_INSERT; FINITE_IMAGE]);;

let TR_BASIC_CARD_IXOPTION = prove
 (`!X. FINITE X ==> CARD (ixoption X) = CARD X + 1`,
  ASM_SMT_TAC[ixoption; CARD_CLAUSES; FINITE_IMAGE; IN_IMAGE; TR_BASIC_IXOPTION_INJ;
    CARD_IMAGE_INJ]);;

let ixsigma = new_definition
 `ixsigma (J:idx->bool) (B:idx->idx->bool) = {ixpair a b | a IN J /\ b IN B a}`;;

let TR_BASIC_IN_IXSIGMA = prove
 (`!J B p. p IN ixsigma J B <=> ?a b. a IN J /\ b IN B a /\ p = ixpair a b`,
  REWRITE_TAC[ixsigma; IN_ELIM_THM] THEN MESON_TAC[]);;

let TR_BASIC_IXPAIR_IN_IXSIGMA = prove
 (`!J B a b. ixpair a b IN ixsigma J B <=> a IN J /\ b IN B a`,
  REWRITE_TAC[TR_BASIC_IN_IXSIGMA; TR_BASIC_IXPAIR] THEN MESON_TAC[]);;

let TR_BASIC_FINITE_IXSIGMA = prove
 (`!J B. FINITE J /\ (!a. a IN J ==> FINITE (B a)) ==> FINITE (ixsigma J B)`,
  ASM_SMT_TAC[ixsigma; FINITE_PRODUCT_DEPENDENT]);;

(* ------------------------------------------------------------------------- *)
(* Numbers.                                                                  *)
(* ------------------------------------------------------------------------- *)

let ixnums = new_definition
 `ixnums n = IMAGE Ixn {i | i < n}`;;

let ixint = new_definition
 `ixint (i:int) = Ixc (Cx (real_of_int i))`;;

let ixreal = new_definition
 `ixreal (r:real) = Ixc (Cx r)`;;

let TR_BASIC_IXNUM_INJ = prove
 (`(!i j. ixint i = ixint j <=> i = j) /\
   (!r s. ixreal r = ixreal s <=> r = s)`,
  REWRITE_TAC[ixint; ixreal; TR_BASIC_IDX_INJ; CX_INJ; GSYM int_eq]);;

let TR_BASIC_IN_IXNUMS = prove
 (`!n a. a IN ixnums n <=> ?i. i < n /\ a = Ixn i`,
  REWRITE_TAC[ixnums; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

let TR_BASIC_FINITE_IXNUMS = prove
 (`!n. FINITE (ixnums n)`,
  SIMP_TAC[ixnums; FINITE_IMAGE; FINITE_NUMSEG_LT]);;

let TR_BASIC_CARD_IXNUMS = prove
 (`!n. CARD (ixnums n) = n`,
  ASM_SMT_TAC[ixnums; CARD_IMAGE_INJ; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* Powers: the lemmas of ixpi for the index set {i | i < n}, so that no      *)
(* proof has to unfold ixpow.                                                *)
(* ------------------------------------------------------------------------- *)


let TR_BASIC_IN_LT = prove
 (`!n i. i IN {j | j < n} <=> i < n`,
  REWRITE_TAC[IN_ELIM_THM]);;

let TR_BASIC_IXFUN_IN_IXPOW = prove
 (`!X n g. ixfun {i | i < n} g IN ixpow X n <=> !i. i < n ==> g i IN X`,
  SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let TR_BASIC_IXAPP_IN_IXPOW = prove
 (`!X n x i. x IN ixpow X n /\ i < n ==> ixapp {i | i < n} x i IN X`,
  ASM_SIMP_TAC[ixpow; TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let TR_BASIC_IXAPP_IXFUN_LT = prove
 (`!n (g:num->idx) i.
        i < n ==> ixapp {i | i < n} (ixfun {i | i < n} g) i = g i`,
  SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let TR_BASIC_IXFUN_EQ_LT = prove
 (`!n (f:num->idx) g.
        ixfun {i | i < n} f = ixfun {i | i < n} g <=> !i. i < n ==> f i = g i`,
  SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let TR_BASIC_IXPOW_EQ_EMPTY = prove
 (`!X n. ixpow X n = {} <=> X = {} /\ ~(n = 0)`,
  REWRITE_TAC[ixpow; TR_BASIC_IXPI_EQ_EMPTY; IN_ELIM_THM; GSYM LT_NZ] THEN
  MESON_TAC[LE_0; LET_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Projections of a pair and extensionality, as rewrites: the simplifier     *)
(* finds the sets that the left-hand side does not name among the            *)
(* assumptions.                                                              *)
(* ------------------------------------------------------------------------- *)

let TR_BASIC_IXFST_IN = prove
 (`!X Y a. a IN ixprod X Y ==> ixfst a IN X`,
  MESON_TAC[TR_BASIC_IXPROD_FST_SND]);;

let TR_BASIC_IXSND_IN = prove
 (`!X Y a. a IN ixprod X Y ==> ixsnd a IN Y`,
  MESON_TAC[TR_BASIC_IXPROD_FST_SND]);;

let TR_BASIC_IXPAIR_FST_SND = prove
 (`!X Y a. a IN ixprod X Y ==> ixpair (ixfst a) (ixsnd a) = a`,
  MESON_TAC[TR_BASIC_IXPROD_FST_SND]);;

let TR_BASIC_IXAPP_IN_IXPI_FWD = prove
 (`!J A x. x IN ixpi (J:B->bool) A
           ==> !i. FINITE J /\ i IN J ==> ixapp J x i IN A i`,
  MESON_TAC[TR_BASIC_IXAPP_IN_IXPI]);;

let TR_BASIC_IXAPP_IN_IXPOW_FWD = prove
 (`!X n x. x IN ixpow X n ==> !i. i < n ==> ixapp {i | i < n} x i IN X`,
  MESON_TAC[TR_BASIC_IXAPP_IN_IXPOW]);;

let TR_BASIC_IXFUN_EQ_IXAPP = prove
 (`!(J:B->bool) A f x.
        FINITE J /\ x IN ixpi J A
        ==> (ixfun J f = x <=> !i. i IN J ==> f i = ixapp J x i) /\
            (x = ixfun J f <=> !i. i IN J ==> ixapp J x i = f i)`,
  ASM_SMT_TAC[TR_BASIC_IN_IXPI; TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN]);;

let TR_BASIC_IXPI_EXT_EQ = prove
 (`!(J:B->bool) A A' x y.
        FINITE J /\ x IN ixpi J A /\ y IN ixpi J A'
        ==> (x = y <=> !i. i IN J ==> ixapp J x i = ixapp J y i)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [SIMP_TAC[]; ASM_MESON_TAC[TR_BASIC_IXPI_EXT]]);;

let TR_BASIC_IXFUN_EQ_IXAPP_LT = prove
 (`!X n f x.
        x IN ixpow X n
        ==> (ixfun {i | i < n} f = x <=>
             !i. i < n ==> f i = ixapp {i | i < n} x i) /\
            (x = ixfun {i | i < n} f <=>
             !i. i < n ==> ixapp {i | i < n} x i = f i)`,
  ASM_SIMP_TAC[ixpow; TR_BASIC_IXFUN_EQ_IXAPP; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let TR_BASIC_IXPOW_EXT_EQ = prove
 (`!X X' n x y.
        x IN ixpow X n /\ y IN ixpow X' n
        ==> (x = y <=>
             !i. i < n ==> ixapp {i | i < n} x i = ixapp {i | i < n} y i)`,
  ASM_SMT_TAC[ixpow; TR_BASIC_IXPI_EXT_EQ; FINITE_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* Quantifiers over the other formats, numbers, emptiness.                   *)
(* ------------------------------------------------------------------------- *)

let TR_BASIC_FORALL_IN_IXSUM = prove
 (`!X Y P. (!a. a IN ixsum X Y ==> P a) <=>
           (!x. x IN X ==> P (ixinl x)) /\ (!y. y IN Y ==> P (ixinr y))`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let TR_BASIC_FORALL_IN_IXSIGMA = prove
 (`!J B P. (!p. p IN ixsigma J B ==> P p) <=>
           (!a b. a IN J /\ b IN B a ==> P (ixpair a b))`,
  REWRITE_TAC[TR_BASIC_IN_IXSIGMA] THEN MESON_TAC[]);;

let TR_BASIC_IXN_IN_IXNUMS = prove
 (`!n i. Ixn i IN ixnums n <=> i < n`,
  REWRITE_TAC[TR_BASIC_IN_IXNUMS; TR_BASIC_IDX_INJ] THEN MESON_TAC[]);;

let TR_BASIC_FORALL_IN_IXNUMS = prove
 (`!n P. (!a. a IN ixnums n ==> P a) <=> (!i. i < n ==> P (Ixn i))`,
  REWRITE_TAC[TR_BASIC_IN_IXNUMS] THEN MESON_TAC[]);;

let TR_BASIC_IXN_SELECT = prove
 (`(!i. (@j. Ixn i = Ixn j) = i) /\ (!i. (@j. Ixn j = Ixn i) = i)`,
  ASM_SMT_TAC[]);;

let TR_BASIC_IXNUMS_EQ_EMPTY = prove
 (`!n. ixnums n = {} <=> n = 0`,
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; TR_BASIC_IN_IXNUMS] THEN
  MESON_TAC[LT_NZ; LT; LE_0; LET_TRANS]);;

let TR_BASIC_IXSUM_EQ_EMPTY = prove
 (`!X Y. ixsum X Y = {} <=> X = {} /\ Y = {}`,
  REWRITE_TAC[ixsum; EMPTY_UNION; IMAGE_EQ_EMPTY]);;

let TR_BASIC_IN_IXOPTION = prove
 (`(!X. ixnone IN ixoption X) /\
   (!X y. ixsome y IN ixoption X <=> y IN X) /\
   (!X. ~(ixoption X = {}))`,
  ASM_SMT_TAC[ixoption; IN_IMAGE; TR_BASIC_IXOPTION_INJ]);;

let TR_BASIC_FORALL_IN_IXOPTION = prove
 (`!X P. (!k. k IN ixoption X ==> P k) <=>
         P ixnone /\ (!y. y IN X ==> P (ixsome y))`,
  REWRITE_TAC[ixoption; IN_INSERT; IN_IMAGE] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sums over formats.                                                        *)
(* ------------------------------------------------------------------------- *)

let TR_BASIC_SUM_IXPROD = prove
 (`!X Y (f:idx->real).
        FINITE X /\ FINITE Y
        ==> sum (ixprod X Y) f = sum X (\x. sum Y (\y. f (ixpair x y)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXPROD_IMAGE; SUM_IMAGE;
    FORALL_PAIR_THM; TR_BASIC_IXPAIR; SUM_SUM_PRODUCT;
    CROSS] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; o_THM]);;

let TR_BASIC_SUM_IXSUM = prove
 (`!X Y (f:idx->real).
        FINITE X /\ FINITE Y
        ==> sum (ixsum X Y) f =
            sum X (\x. f (ixinl x)) + sum Y (\y. f (ixinr y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ixsum] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
  ASM_SMT_TAC[FINITE_IMAGE; DISJOINT; IN_IMAGE; TR_BASIC_IXSUM_INJ; SUM_IMAGE;
    o_DEF]);;

let TR_BASIC_SUM_IXNUMS = prove
 (`!n (f:idx->real). sum (ixnums n) f = sum {i | i < n} (\i. f (Ixn i))`,
  ASM_SMT_TAC[ixnums; SUM_IMAGE; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* A bijection from a map and its inverse.                                   *)
(* ------------------------------------------------------------------------- *)

let TR_BASIC_BIJ_INVERSES = prove
 (`!(f:A->B) g s t.
        (!x. x IN s ==> f x IN t /\ g (f x) = x) /\
        (!y. y IN t ==> g y IN s /\ f (g y) = y)
        ==> BIJ f s t`,
  REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The typing tactics of the codes.                                          *)
(*                                                                           *)
(* TR_IX_TAC proves a goal that says where a code lies, that a format is     *)
(* finite or that it is not empty, from the assumptions: FINITE s, t IN s,   *)
(* ~(s = {}), under quantifiers, implications and conjunctions. A            *)
(* constructor (ixpair, ixinl, ixinr, ixfun, Ixn, ixsome, ixnone) is checked *)
(* against the format; for a destructor (ixfst, ixsnd, ixapp) the format is  *)
(* computed from the assumption about its argument; anything else is found   *)
(* among the assumptions, or reduced by an assumption or a given theorem of  *)
(* the form .. ==> f x IN s. It proves the goal or fails.                    *)
(* GEN_TR_IX_TAC thl takes in thl equations that unfold formats (used on the *)
(* goal and on the assumptions) and implications .. ==> t IN s (rules).      *)
(*                                                                           *)
(* TR_IX_EXT_TAC proves an equation between codes by extensionality along    *)
(* the format of one side (pairs by ixfst and ixsnd, functions by ixapp),    *)
(* computing with ixfst (ixpair a b) = a and ixapp J (ixfun J g) i = g i.    *)
(*                                                                           *)
(* TR_IX_BIJ_TAC g proves BIJ f s t from the inverse g with the two.         *)
(* ------------------------------------------------------------------------- *)

let TR_BASIC_IXFUN_IN_IXPI_IMP = prove
 (`!J A (g:B->idx).
        FINITE J /\ (!i. i IN J ==> g i IN A i) ==> ixfun J g IN ixpi J A`,
  SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI]);;

let tr_ix_synth =
  let is_mem tm = is_binary "IN" tm in
  let fin = [TR_BASIC_FINITE_IXNUMS; TR_BASIC_FINITE_IXPROD;
             TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXPI;
             TR_BASIC_FINITE_IXPOW; TR_BASIC_FINITE_IXSIGMA;
             TR_BASIC_FINITE_IXOPTION; FINITE_NUMSEG_LT; FINITE_NUMSEG;
             FINITE_CROSS; FINITE_INSERT; FINITE_EMPTY; FINITE_UNION;
             FINITE_DELETE; FINITE_SING; IN_INSERT; NOT_IN_EMPTY;
             TR_BASIC_IN_LT; IN_ELIM_THM] in
  let side thl asl tm =
    TAC_PROOF((map (fun th -> "",th) asl,tm),
              RULE_ASSUM_TAC(PURE_REWRITE_RULE[TR_BASIC_IN_LT]) THEN
              ASM_SIMP_TAC(thl @ fin) THEN TRY ASM_ARITH_TAC) in
  let norm thl th =
    CONV_RULE(RAND_CONV(PURE_REWRITE_CONV thl THENC TRY_CONV BETA_CONV)) th in
  let rec synth thl asl tm =
    try norm thl
         (find (fun th -> is_mem(concl th) && aconv (lhand(concl th)) tm) asl)
    with Failure _ ->
    match tm with
      Comb(Const("ixfst",_),a) ->
        norm thl (MATCH_MP TR_BASIC_IXFST_IN (synth thl asl a))
    | Comb(Const("ixsnd",_),a) ->
        norm thl (MATCH_MP TR_BASIC_IXSND_IN (synth thl asl a))
    | Comb(Comb(Comb(Const("ixapp",_),j),x),i) ->
        let th = synth thl asl x in
        let th1 =
          try SPEC i (MATCH_MP TR_BASIC_IXAPP_IN_IXPI_FWD th)
          with Failure _ -> SPEC i (MATCH_MP TR_BASIC_IXAPP_IN_IXPOW_FWD th) in
        let th2 = MP th1 (side thl asl (lhand(concl th1))) in
        if aconv (lhand(concl th2)) tm then norm thl th2
        else failwith "tr_ix_synth: another index set"
    | _ -> failwith "tr_ix_synth" in
  synth;;

let (GEN_TR_IX_TAC:thm list->tactic) =
  let is_mem tm = is_binary "IN" tm in
  let fin = [TR_BASIC_FINITE_IXNUMS; TR_BASIC_FINITE_IXPROD;
             TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXPI;
             TR_BASIC_FINITE_IXPOW; TR_BASIC_FINITE_IXSIGMA;
             TR_BASIC_FINITE_IXOPTION; FINITE_NUMSEG_LT; FINITE_NUMSEG;
             FINITE_CROSS; FINITE_INSERT; FINITE_EMPTY; FINITE_UNION;
             FINITE_DELETE; FINITE_SING; IN_INSERT; NOT_IN_EMPTY;
             TR_BASIC_IN_LT; IN_ELIM_THM]
  and ne = [TR_BASIC_IXPROD_EQ_EMPTY; TR_BASIC_IXPOW_EQ_EMPTY;
            TR_BASIC_IXNUMS_EQ_EMPTY; TR_BASIC_IXSUM_EQ_EMPTY;
            TR_BASIC_IN_IXOPTION; TR_BASIC_IXPI_EQ_EMPTY; NOT_INSERT_EMPTY;
            DE_MORGAN_THM; NOT_EXISTS_THM]
  and intro = [TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXINL_IN_IXSUM;
               TR_BASIC_IXPAIR_IN_IXSIGMA; TR_BASIC_IXN_IN_IXNUMS;
               TR_BASIC_IXFUN_IN_IXPOW; TR_BASIC_IN_IXOPTION;
               TR_BASIC_IN_LT] in
  let is_rule th =
    let c = snd(strip_forall(concl th)) in
    is_imp c && is_mem(snd(strip_forall(rand c))) in
  let is_dest t =
    type_of t = `:idx` &&
    (try mem (fst(dest_const(fst(strip_comb t)))) ["ixfst"; "ixsnd"; "ixapp"]
     with Failure _ -> false) in
  let facts_tac thl : tactic = fun (asl,w as gl) ->
    let ths = map snd asl in
    let fs = itlist (fun t acc ->
      try CONJUNCTS(PURE_REWRITE_RULE[IN_ELIM_THM] (tr_ix_synth thl ths t)) @
          acc
      with Failure _ -> acc) (find_terms is_dest w) [] in
    if fs = [] then NO_TAC gl
    else (ASM_SIMP_TAC(fs @ thl @ fin @ intro) THEN NO_TAC) gl in
  let rec tac thl rules n : tactic = fun (asl,w as gl) ->
    if n = 0 then failwith "TR_IX_TAC: too deep" else
    let self = tac thl rules (n - 1) in
    if is_forall w then (GEN_TAC THEN self) gl
    else if is_imp w then (DISCH_THEN STRIP_ASSUME_TAC THEN self) gl
    else if is_conj w then (CONJ_TAC THEN self) gl
    else if w = `T` then ACCEPT_TAC TRUTH gl
    else if is_mem w then
      let t = lhand w in
      let hd = try fst(dest_const(fst(strip_comb t))) with Failure _ -> "" in
      if is_cond t then (COND_CASES_TAC THEN self) gl
      else if hd = "ixfun" then
        (FIRST [GEN_REWRITE_TAC I [TR_BASIC_IXFUN_IN_IXPOW];
                MATCH_MP_TAC TR_BASIC_IXFUN_IN_IXPI_IMP THEN BETA_TAC;
                CONV_TAC(RAND_CONV(PURE_REWRITE_CONV thl)) THEN
                MATCH_MP_TAC TR_BASIC_IXFUN_IN_IXPI_IMP THEN BETA_TAC;
                CONV_TAC(RAND_CONV(PURE_REWRITE_CONV thl)) THEN
                GEN_REWRITE_TAC I [TR_BASIC_IXFUN_IN_IXPOW]] THEN
         BETA_TAC THEN self) gl
      else if mem hd ["ixpair"; "ixinl"; "ixinr"; "Ixn"; "ixsome"; "ixnone"]
      then
        (FIRST [GEN_REWRITE_TAC I intro;
                CONV_TAC(RAND_CONV(PURE_REWRITE_CONV thl)) THEN
                GEN_REWRITE_TAC I intro] THEN self) gl
      else
        (try let th = tr_ix_synth thl (map snd asl) t in
             FIRST [MATCH_ACCEPT_TAC th;
                    CONV_TAC(RAND_CONV(PURE_REWRITE_CONV thl)) THEN
                    MATCH_ACCEPT_TAC th;
                    MP_TAC th THEN ASM_SIMP_TAC thl THEN NO_TAC] gl
         with Failure _ ->
           FIRST
            [FIRST_ASSUM(fun th ->
               if is_rule th then MATCH_MP_TAC th THEN self else NO_TAC);
             FIRST(map (fun th -> MATCH_MP_TAC th THEN self) rules);
             ASM_SIMP_TAC(thl @ fin) THEN NO_TAC;
             facts_tac thl] gl)
    else if is_neg w then
      FIRST [ASM_SIMP_TAC(thl @ ne @ fin) THEN TRY ASM_ARITH_TAC THEN NO_TAC;
             facts_tac thl] gl
    else
      FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC;
             ASM_SIMP_TAC(thl @ fin @ intro) THEN NO_TAC;
             facts_tac thl;
             if is_comb w && type_of(rand w) = `:num` then ASM_ARITH_TAC
             else NO_TAC] gl in
  fun thl ->
    let rules = filter is_rule thl in
    let eqs = filter (fun th -> not(is_rule th)) thl in
    RULE_ASSUM_TAC(PURE_REWRITE_RULE[TR_BASIC_IN_LT]) THEN tac eqs rules 40;;

let (TR_IX_TAC:tactic) = GEN_TR_IX_TAC [];;

let (GEN_TR_IX_EXT_TAC:thm list->tactic) =
  let comp = [TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXAPP_IXFUN_LT;
              TR_BASIC_IXCASE; TR_BASIC_IN_LT; TR_BASIC_FINITE_IXNUMS;
              TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXSUM;
              TR_BASIC_FINITE_IXPI; TR_BASIC_FINITE_IXPOW;
              TR_BASIC_FINITE_IXSIGMA; FINITE_NUMSEG_LT; FINITE_CROSS] in
  let fin_tac thl = GEN_TR_IX_TAC thl in
  let prove_side thl asl tm =
    TAC_PROOF((map (fun th -> "",th) asl,tm),fin_tac thl) in
  let is_neutral tm =
    is_var tm ||
    (try mem (fst(dest_const(fst(strip_comb tm)))) ["ixfst"; "ixsnd"; "ixapp"]
     with Failure _ -> false) in
  let rec ext thl n : tactic = fun (asl,w as gl) ->
    if n = 0 then failwith "TR_IX_EXT_TAC: too deep" else
    let self = ext thl (n - 1) in
    if is_forall w then (GEN_TAC THEN self) gl
    else if is_imp w then (DISCH_THEN STRIP_ASSUME_TAC THEN self) gl
    else if is_conj w then (CONJ_TAC THEN self) gl
    else if not(is_eq w) then (ASM_SIMP_TAC(thl @ comp) THEN NO_TAC) gl
    else
      let l,r = dest_eq w in
      if aconv l r then REFL_TAC gl else
      let thms = map snd asl in
      let ty tm = if is_neutral tm then tr_ix_synth thl thms tm
                  else failwith "not neutral" in
      let step =
        try let th = try ty r with Failure _ -> ty l in
            let x = lhand(concl th) and s = rand(concl th) in
            let onr = aconv x r in
            let other = if onr then l else r in
            let sh = fst(dest_const(fst(strip_comb s))) in
            if sh = "ixprod" then
              let eq = SYM(MATCH_MP TR_BASIC_IXPAIR_FST_SND th) in
              let here = if onr then RAND_CONV else LAND_CONV
              and there = if onr then LAND_CONV else RAND_CONV in
              let tac2 =
                try let th' = ty other in
                    if fst(dest_const(fst(strip_comb(rand(concl th'))))) =
                       "ixprod"
                    then GEN_REWRITE_TAC there
                          [SYM(MATCH_MP TR_BASIC_IXPAIR_FST_SND th')]
                    else ALL_TAC
                with Failure _ -> ALL_TAC in
              GEN_REWRITE_TAC here [eq] THEN tac2 THEN
              GEN_REWRITE_TAC I [el 2 (CONJUNCTS TR_BASIC_IXPAIR)] THEN
              CONJ_TAC
            else if sh = "ixpi" then
              let j = lhand s in
              let fj = prove_side thl thms
                        (mk_icomb(mk_const("FINITE",[]),j)) in
              (try let th' = ty other in
                   GEN_REWRITE_TAC I
                    [MATCH_MP TR_BASIC_IXPI_EXT_EQ
                      (if onr then CONJ fj (CONJ th' th)
                       else CONJ fj (CONJ th th'))]
               with Failure _ ->
                   GEN_REWRITE_TAC I
                    [MATCH_MP TR_BASIC_IXFUN_EQ_IXAPP (CONJ fj th)]) THEN
              GEN_TAC THEN DISCH_TAC THEN BETA_TAC
            else if sh = "ixpow" then
              (try let th' = ty other in
                   GEN_REWRITE_TAC I
                    [MATCH_MP TR_BASIC_IXPOW_EXT_EQ
                      (if onr then CONJ th' th else CONJ th th')]
               with Failure _ ->
                   GEN_REWRITE_TAC I
                    [MATCH_MP TR_BASIC_IXFUN_EQ_IXAPP_LT th]) THEN
              GEN_TAC THEN DISCH_TAC THEN BETA_TAC
            else NO_TAC
        with Failure _ -> NO_TAC in
      FIRST [CHANGED_TAC(ASM_SIMP_TAC(thl @ comp)) THEN self;
             step THEN self;
             FIRST_ASSUM(fun th -> if is_eq(concl th) then
                                     SUBST1_TAC(SYM th) THEN REFL_TAC
                                   else NO_TAC)] gl in
  fun thl -> ext thl 30;;

let (TR_IX_EXT_TAC:tactic) = GEN_TR_IX_EXT_TAC [];;

let (GEN_TR_IX_BIJ_TAC:thm list->term->tactic) = fun thl g ->
  MATCH_MP_TAC TR_BASIC_BIJ_INVERSES THEN EXISTS_TAC g THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [GEN_TR_IX_TAC thl; GEN_TR_IX_EXT_TAC thl;
    GEN_TR_IX_TAC thl; GEN_TR_IX_EXT_TAC thl];;

let (TR_IX_BIJ_TAC:term->tactic) = GEN_TR_IX_BIJ_TAC [];;

(* ------------------------------------------------------------------------- *)
(* TR_ASM_MATCH_MP_TAC th: MATCH_MP_TAC for a lemma  a /\ b /\ .. ==> c  whose *)
(* first hypothesis a is the setting (a price, a finite index set ..) and    *)
(* names variables that c does not: a is taken from the assumptions, so no   *)
(* witness has to be written.                                                *)
(* ------------------------------------------------------------------------- *)

let (TR_ASM_MATCH_MP_TAC:thm->tactic) = fun th ->
  let th' = ONCE_REWRITE_RULE[IMP_CONJ] th in
  FIRST_ASSUM(fun a ->
    let th'' = MATCH_MP th' a in
    MATCH_MP_TAC th'' ORELSE MATCH_ACCEPT_TAC th'');;
