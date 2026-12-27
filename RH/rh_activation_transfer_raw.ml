(* ========================================================================= *)
(* Passing from spectra on a ring to a virtual spectral algebra. The zero    *)
(* kernel (elements with empty last spectrum) of the spectra need not be     *)
(* trivial; the quotient by it carries a spectral algebra structure over the *)
(* residue field, through which the label spectra pass unchanged.            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Rings are those of Library/ringtheory.ml (commutative): the ring is    *)
(*    r:R ring, the field is k:K ring with field k, the map from the ring    *)
(*    to the field is pr:R->K with ring_homomorphism (r,k) pr, and the ring  *)
(*    that carries the spectra is rb:B ring. The labels are a label set      *)
(*    Ls:L->bool and the ring of the functions from the labels to r is       *)
(*    product_ring Ls (\l. r) (elements EXTENSIONAL on Ls); a constant       *)
(*    label c is RESTRICTION Ls (\l. c), the composition of pr with f is     *)
(*    RESTRICTION Ls (\l. pr (f l)).                                         *)
(*  - Spectra are the predicate rh_transfer_spectra r k pr Ls m rb label     *)
(*    spec: first the typing (field k, pr a ring homomorphism, label a ring  *)
(*    homomorphism from product_ring Ls (\l. r) to rb), then the laws, for   *)
(*    carrier elements: spec 0 x is empty; spec i x increases with i; it     *)
(*    lies in spec m x; spec m 1 has at most the zero momentum; the          *)
(*    spectrum of a sum; of a multiple by a constant label; spec m (label f) *)
(*    is empty if pr sends every f l to 0.                                   *)
(*  - The product axiom is rh_transfer_spectra_product rb spec. A splitting  *)
(*    for u, b is the predicate rh_transfer_spectra_split r Ls rb label      *)
(*    spec u b rel: a relation rel with its laws on carrier elements (the    *)
(*    law that every x is a sum y + z with rel y z gives carrier elements);  *)
(*    a splitting for --u, --b, reversed, is one for u, b                    *)
(*    (RH_TRANSFER_SPECTRA_SPLIT_REVERSE). That the coordinate of P at u is  *)
(*    at most b is lib_ereal_le (rh_momentum_coord P u) (lib_ereal b).       *)
(*  - The zero kernel is the set rh_transfer_spectra_null_ideal rb m spec,   *)
(*    the null ideal (an ideal by RH_TRANSFER_SPECTRA_NULL_IDEAL).           *)
(*  - The descent, RH_TRANSFER_SPECTRA_DESCEND, exhibits the spectral        *)
(*    algebra (RH/rh_activation_transfer_defs.ml) on the type B->bool of     *)
(*    the quotient ring (cosets of the null ideal): its ring                 *)
(*    A:(B->bool) ring, algebra map alg, spectra spec', and the ring         *)
(*    homomorphism phi from product_ring Ls (\l. k), commuting with the      *)
(*    algebra maps on constant labels.                                       *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_momentum.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Spectra on a ring.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_transfer_spectra = new_definition
 `rh_transfer_spectra (r:R ring) (k:K ring) (pr:R->K) (Ls:L->bool) (m:num)
                      (rb:B ring) (label:(L->R)->B)
                      (spec:num->B->momentum->bool) <=>
    field k /\ ring_homomorphism (r,k) pr /\
    ring_homomorphism (product_ring Ls (\l. r),rb) label /\
    (!x. x IN ring_carrier rb ==> spec 0 x = {}) /\
    (!i j x. i <= j /\ x IN ring_carrier rb ==> spec i x SUBSET spec j x) /\
    (!i x. x IN ring_carrier rb ==> spec i x SUBSET spec m x) /\
    spec m (ring_1 rb) SUBSET {rh_momentum_zero} /\
    (!i x y. x IN ring_carrier rb /\ y IN ring_carrier rb
             ==> spec i (ring_add rb x y) SUBSET spec i x UNION spec i y) /\
    (!i c x. c IN ring_carrier r /\ x IN ring_carrier rb
             ==> spec i (ring_mul rb (label (RESTRICTION Ls (\l. c))) x)
                 SUBSET spec i x) /\
    (!f. f IN ring_carrier (product_ring Ls (\l. r)) /\
         (!l. l IN Ls ==> pr (f l) = ring_0 k)
         ==> spec m (label f) = {})`;;

let RH_TRANSFER_SPECTRA_HOM = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec.
        rh_transfer_spectra r k pr Ls m rb label spec
        ==> ring_homomorphism (product_ring Ls (\l. r),rb) label`,
  REWRITE_TAC[rh_transfer_spectra] THEN MESON_TAC[]);;

let RH_TRANSFER_SPECTRA_PR = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec.
        rh_transfer_spectra r k pr Ls m rb label spec
        ==> ring_homomorphism (r,k) pr`,
  REWRITE_TAC[rh_transfer_spectra] THEN MESON_TAC[]);;

let RH_TRANSFER_SPECTRA_BOUND = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec i x.
        rh_transfer_spectra r k pr Ls m rb label spec /\ x IN ring_carrier rb
        ==> spec i x SUBSET spec m x`,
  REWRITE_TAC[rh_transfer_spectra] THEN MESON_TAC[]);;

let RH_TRANSFER_SPECTRA_ADD = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec i x y.
        rh_transfer_spectra r k pr Ls m rb label spec /\
        x IN ring_carrier rb /\ y IN ring_carrier rb
        ==> spec i (ring_add rb x y) SUBSET spec i x UNION spec i y`,
  REWRITE_TAC[rh_transfer_spectra] THEN MESON_TAC[]);;

let RH_TRANSFER_SPECTRA_SCALAR = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec i c x.
        rh_transfer_spectra r k pr Ls m rb label spec /\
        c IN ring_carrier r /\ x IN ring_carrier rb
        ==> spec i (ring_mul rb (label (RESTRICTION Ls (\l. c))) x)
            SUBSET spec i x`,
  REWRITE_TAC[rh_transfer_spectra] THEN MESON_TAC[]);;

let RH_TRANSFER_SPECTRA_KERNEL = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec.
        rh_transfer_spectra r k pr Ls m rb label spec
        ==> !f. f IN ring_carrier (product_ring Ls (\l. r)) /\
                (!l. l IN Ls ==> pr (f l) = ring_0 k)
                ==> spec m (label f) = {}`,
  REWRITE_TAC[rh_transfer_spectra] THEN MESON_TAC[]);;

let RH_TRANSFER_SPECTRA_LABEL_NEG_ONE = prove
 (`!(r:R ring) (Ls:L->bool) (rb:B ring) label.
        ring_homomorphism (product_ring Ls (\l. r),rb) label
        ==> label (RESTRICTION Ls (\l. ring_neg r (ring_1 r))) =
            ring_neg rb (ring_1 rb)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION Ls (\l:L. ring_neg r (ring_1 (r:R ring))) =
    ring_neg (product_ring Ls (\l:L. r)) (ring_1 (product_ring Ls (\l:L. r)))`
  SUBST1_TAC THENL
   [SIMP_TAC[PRODUCT_RING; RESTRICTION_EXTENSION; RESTRICTION];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG; RING_1]);;

let RH_TRANSFER_SPECTRA_LABEL_NEG_MUL = prove
 (`!(r:R ring) (Ls:L->bool) (rb:B ring) label x.
        ring_homomorphism (product_ring Ls (\l. r),rb) label /\
        x IN ring_carrier rb
        ==> ring_mul rb (label (RESTRICTION Ls (\l. ring_neg r (ring_1 r)))) x =
            ring_neg rb x`,
  ASM_SMT_TAC[RH_TRANSFER_SPECTRA_LABEL_NEG_ONE; RING_MUL_LNEG; RING_1; RING_MUL_LID]);;

let RH_TRANSFER_SPECTRA_SPEC_ZERO = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec i.
        rh_transfer_spectra r k pr Ls m rb label spec
        ==> spec i (ring_0 rb) = {}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `spec (m:num) (ring_0 (rb:B ring)) = ({}:momentum->bool)`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RH_TRANSFER_SPECTRA_HOM) THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_0) THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_TRANSFER_SPECTRA_KERNEL) THEN
    REWRITE_TAC[RING_0; PRODUCT_RING; RESTRICTION] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RH_TRANSFER_SPECTRA_PR];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_TRANSFER_SPECTRA_BOUND; RING_0]);;

let RH_TRANSFER_SPECTRA_SPEC_NEG = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec i x.
        rh_transfer_spectra r k pr Ls m rb label spec /\ x IN ring_carrier rb
        ==> spec i (ring_neg rb x) = spec i x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TRANSFER_SPECTRA_HOM) THEN
  SUBGOAL_THEN
   `!z:B. z IN ring_carrier rb
          ==> spec (i:num) (ring_neg rb z) SUBSET (spec i z:momentum->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `ring_neg r (ring_1 (r:R ring))`; `z:B`] o
      MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TRANSFER_SPECTRA_SCALAR)) THEN
    ASM_SIMP_TAC[RING_NEG; RING_1; RH_TRANSFER_SPECTRA_LABEL_NEG_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_NEG; RING_NEG_NEG]);;

let RH_TRANSFER_SPECTRA_SPEC_SUB = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec i x y.
        rh_transfer_spectra r k pr Ls m rb label spec /\
        x IN ring_carrier rb /\ y IN ring_carrier rb
        ==> spec i (ring_sub rb x y) SUBSET spec i x UNION spec i y`,
  ASM_SMT_TAC[ring_sub; RH_TRANSFER_SPECTRA_SPEC_NEG; RH_TRANSFER_SPECTRA_ADD; RING_NEG]);;

let RH_TRANSFER_SPECTRA_SPEC_SUM = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec i
    (t:I->bool) f P.
        rh_transfer_spectra r k pr Ls m rb label spec /\ FINITE t /\
        (!j. j IN t ==> f j IN ring_carrier rb) /\
        P IN spec i (ring_sum rb t f)
        ==> ?j. j IN t /\ P IN spec i (f j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(P:momentum) IN spec (i:num) (ring_sum rb (t:I->bool) (f:I->B))` THEN
  SPEC_TAC(`P:momentum`,`P:momentum`) THEN
  UNDISCH_TAC `!j. j IN t ==> (f:I->B) j IN ring_carrier rb` THEN
  UNDISCH_TAC `FINITE (t:I->bool)` THEN
  SPEC_TAC(`t:I->bool`,`t:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_TRANSFER_SPECTRA_SPEC_ZERO; RING_SUM_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `s:I->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `P:momentum` THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `(f:I->B) a`; `ring_sum rb (s:I->bool) (f:I->B)`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TRANSFER_SPECTRA_ADD)) THEN
  ASM_SMT_TAC[RING_SUM]);;

let RH_TRANSFER_SPECTRA_SUBSET_SUM_OF_DISJOINT = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec x y j.
        rh_transfer_spectra r k pr Ls m rb label spec /\
        x IN ring_carrier rb /\ y IN ring_carrier rb /\
        DISJOINT (spec m x) (spec m y)
        ==> spec j x SUBSET spec j (ring_add rb x y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`j:num`; `ring_add rb (x:B) y`; `y:B`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TRANSFER_SPECTRA_SPEC_SUB)) THEN
  SUBGOAL_THEN `ring_sub rb (ring_add rb x y) y = (x:B)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[ring_sub; GSYM RING_ADD_ASSOC; RING_NEG; RING_ADD_RNEG;
                 RING_ADD_RZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`j:num`; `x:B`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TRANSFER_SPECTRA_BOUND)) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`j:num`; `y:B`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TRANSFER_SPECTRA_BOUND)) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `DISJOINT (spec (m:num) (x:B)) (spec m (y:B):momentum->bool)` THEN
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The product axiom (failure direction) and splittings across a cut.        *)
(* ------------------------------------------------------------------------- *)

let rh_transfer_spectra_product = new_definition
 `rh_transfer_spectra_product (rb:B ring) (spec:num->B->momentum->bool) <=>
    !i x y P. x IN ring_carrier rb /\ y IN ring_carrier rb /\
              P IN spec i (ring_mul rb x y)
              ==> ?X Y a b. rh_momentum_sums_to X Y P /\
                            X IN spec (a + 1) x /\ Y IN spec (b + 1) y /\
                            a < i /\ b < i /\
                            (~(X = rh_momentum_zero) \/
                             ~(Y = rh_momentum_zero)
                             ==> a + b < i)`;;

let rh_transfer_spectra_split = new_definition
 `rh_transfer_spectra_split (r:R ring) (Ls:L->bool) (rb:B ring)
                            (label:(L->R)->B) (spec:num->B->momentum->bool)
                            (u:real^2) (b:real) (rel:B->B->bool) <=>
    (!x y x' y'. x IN ring_carrier rb /\ y IN ring_carrier rb /\
                 x' IN ring_carrier rb /\ y' IN ring_carrier rb /\
                 rel x y /\ rel x' y'
                 ==> rel (ring_add rb x x') (ring_add rb y y')) /\
    (!c x y. c IN ring_carrier r /\
             x IN ring_carrier rb /\ y IN ring_carrier rb /\ rel x y
             ==> rel (ring_mul rb (label (RESTRICTION Ls (\l. c))) x)
                     (ring_mul rb (label (RESTRICTION Ls (\l. c))) y)) /\
    (!x. x IN ring_carrier rb
         ==> ?y z. y IN ring_carrier rb /\ z IN ring_carrier rb /\
                   rel y z /\ ring_add rb y z = x) /\
    (!i x y. x IN ring_carrier rb /\ y IN ring_carrier rb /\ rel x y
             ==> spec i x SUBSET
                 spec i (ring_add rb x y) INTER
                 {P | lib_ereal_le (rh_momentum_coord P u) (lib_ereal b)}) /\
    (!i x y. x IN ring_carrier rb /\ y IN ring_carrier rb /\ rel x y
             ==> spec i y SUBSET
                 spec i (ring_add rb x y) INTER
                 {P | lib_ereal_le (lib_ereal b) (rh_momentum_coord P u)})`;;

let RH_TRANSFER_SPECTRA_SPLIT_SUB = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec u b rel
    x y x' y'.
        rh_transfer_spectra r k pr Ls m rb label spec /\
        rh_transfer_spectra_split r Ls rb label spec u b rel /\
        x IN ring_carrier rb /\ y IN ring_carrier rb /\
        x' IN ring_carrier rb /\ y' IN ring_carrier rb /\
        rel x y /\ rel x' y'
        ==> rel (ring_sub rb x x') (ring_sub rb y y')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_transfer_spectra_split] THEN
  STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TRANSFER_SPECTRA_HOM) THEN
  SUBGOAL_THEN `(rel:B->B->bool) (ring_neg rb x') (ring_neg rb y')`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_neg rb (x':B) =
      ring_mul rb (label (RESTRICTION Ls (\l:L. ring_neg r (ring_1 (r:R ring)))))
               x' /\
      ring_neg rb (y':B) =
      ring_mul rb (label (RESTRICTION Ls (\l:L. ring_neg r (ring_1 r))))
               y'`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SIMP_TAC[RH_TRANSFER_SPECTRA_LABEL_NEG_MUL]; ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_1];
    ALL_TAC] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG]);;

let RH_TRANSFER_SPECTRA_SPLIT_REVERSE = prove
 (`!(r:R ring) (Ls:L->bool) (rb:B ring) label spec (u:real^2) b rel.
        rh_transfer_spectra_split r Ls rb label spec (--u) (--b) rel
        ==> rh_transfer_spectra_split r Ls rb label spec u b
              (\x y. rel y x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_transfer_spectra_split; RH_MOMENTUM_COORD_NEG;
    GSYM(CONJUNCT1(CONJUNCT2 lib_ereal_neg)); LIB_EREAL_LE_NEG] THEN
  ASM_SMT_TAC[RING_ADD_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The null ideal and the descent to a virtual spectral algebra.             *)
(* ------------------------------------------------------------------------- *)

let rh_transfer_spectra_null_ideal = new_definition
 `rh_transfer_spectra_null_ideal (rb:B ring) (m:num)
                                 (spec:num->B->momentum->bool) =
    {x | x IN ring_carrier rb /\ spec m x = {}}`;;

let RH_TRANSFER_SPECTRA_NULL_IDEAL = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec.
        rh_transfer_spectra r k pr Ls m rb label spec /\
        rh_transfer_spectra_product rb spec
        ==> ring_ideal rb (rh_transfer_spectra_null_ideal rb m spec)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_ideal; rh_transfer_spectra_null_ideal; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[RING_0];
    ASM_SMT_TAC[RH_TRANSFER_SPECTRA_SPEC_ZERO];
    ASM_SMT_TAC[RING_NEG; RH_TRANSFER_SPECTRA_SPEC_NEG];
    ASM_SMT_TAC[RING_ADD; RH_TRANSFER_SPECTRA_ADD];
    ASM_SMT_TAC[RING_MUL; rh_transfer_spectra_product;
      RH_TRANSFER_SPECTRA_BOUND]]);;

let RH_TRANSFER_SPECTRA_SUB_NULL = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec i x y.
        rh_transfer_spectra r k pr Ls m rb label spec /\
        x IN ring_carrier rb /\ y IN ring_carrier rb /\
        spec m (ring_sub rb x y) = {}
        ==> spec i x SUBSET spec i y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `y:B`; `ring_sub rb (x:B) y`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TRANSFER_SPECTRA_ADD)) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `ring_sub rb (x:B) y`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TRANSFER_SPECTRA_BOUND)) THEN
  ASM_SIMP_TAC[RING_SUB; RING_RULE `ring_add r y (ring_sub r x y) = x:B`] THEN
  SET_TAC[]);;

let RH_TRANSFER_SPECTRA_COSET_EQ = prove
 (`!(rb:B ring) j m (spec:num->B->momentum->bool) x y.
        ring_ideal rb j /\
        (!x. x IN j <=> x IN ring_carrier rb /\ spec m x = {}) /\
        x IN ring_carrier rb /\ y IN ring_carrier rb
        ==> (ring_coset rb j x = ring_coset rb j y <=>
             spec m (ring_sub rb x y) = {})`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_COSET_EQ; RING_SUB]);;

let RH_TRANSFER_SPECTRA_COSET_SELECT = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec j i x.
        rh_transfer_spectra r k pr Ls m rb label spec /\
        ring_ideal rb j /\
        (!x. x IN j <=> x IN ring_carrier rb /\ spec m x = {}) /\
        x IN ring_carrier rb
        ==> spec i (@y. y IN ring_carrier rb /\
                        ring_coset rb j y = ring_coset rb j x) = spec i x`,
  ASM_SMT_TAC[SUBSET_ANTISYM_EQ; RH_TRANSFER_SPECTRA_SUB_NULL; RH_TRANSFER_SPECTRA_COSET_EQ]);;

let RH_TRANSFER_SPECTRA_FIBER = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec j f1 f2.
        rh_transfer_spectra r k pr Ls m rb label spec /\
        ring_ideal rb j /\
        (!x. x IN j <=> x IN ring_carrier rb /\ spec m x = {}) /\
        f1 IN ring_carrier (product_ring Ls (\l. r)) /\
        f2 IN ring_carrier (product_ring Ls (\l. r)) /\
        (!l. l IN Ls ==> pr (f1 l) = pr (f2 l))
        ==> ring_coset rb j (label f1) = ring_coset rb j (label f2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TRANSFER_SPECTRA_HOM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TRANSFER_SPECTRA_PR) THEN
  ASM_SIMP_TAC[RING_COSET_EQ; RING_SUB; RING_HOMOMORPHISM_IN_CARRIER] THEN
  SUBGOAL_THEN
   `ring_sub rb ((label:(L->R)->B) f1) (label f2) =
    label (ring_sub (product_ring Ls (\l:L. (r:R ring))) f1 f2)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_TRANSFER_SPECTRA_KERNEL) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  X_GEN_TAC `l:L` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ring_sub; PRODUCT_RING; RESTRICTION] THEN
  ASM_SMT_TAC[ring_sub; RING_HOMOMORPHISM_SUB; RING_SUB_REFL; RING_HOMOMORPHISM_IN_CARRIER;
    PRODUCT_RING; IN_CARTESIAN_PRODUCT]);;

let RH_TRANSFER_SPECTRA_FACTOR_HOM = prove
 (`!(P:X ring) (Q:Z ring) (A:Y ring) psi Pr lf.
        ring_homomorphism (P,A) psi /\ ring_homomorphism (P,Q) Pr /\
        (!f. f IN ring_carrier Q
             ==> lf f IN ring_carrier P /\ Pr (lf f) = f) /\
        (!f1 f2. f1 IN ring_carrier P /\ f2 IN ring_carrier P /\ Pr f1 = Pr f2
               ==> psi f1 = psi f2)
        ==> ring_homomorphism (Q,A) (\f. psi (lf f))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`P:X ring`; `A:Y ring`; `psi:X->Y`] ring_homomorphism) THEN
  MP_TAC(ISPECL [`P:X ring`; `Q:Z ring`; `Pr:X->Z`] ring_homomorphism) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[RING_1; RING_ADD; RING_MUL]);;

let RH_TRANSFER_SPECTRA_PR_HOM = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool).
        ring_homomorphism (r,k) pr
        ==> ring_homomorphism (product_ring Ls (\l. r),product_ring Ls (\l. k))
                              (\f1. RESTRICTION Ls (\l. pr (f1 l)))`,
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_HOMOMORPHISM; PRODUCT_RING;
    RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION; IN_CARTESIAN_PRODUCT; RESTRICTION]);;

let RH_TRANSFER_SPECTRA_DIAG_HOM = prove
 (`!(k:K ring) (Ls:L->bool).
        ring_homomorphism (k,product_ring Ls (\l. k))
                          (\c. RESTRICTION Ls (\l. c))`,
  MATCH_ACCEPT_TAC RING_HOMOMORPHISM_DIAGONAL);;

let RH_TRANSFER_SPECTRA_LIFT = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) f.
        ring_homomorphism (r,k) pr /\
        (!z. z IN ring_carrier k ==> ?x. x IN ring_carrier r /\ pr x = z) /\
        f IN ring_carrier (product_ring Ls (\l. k))
        ==> RESTRICTION Ls (\l. @x. x IN ring_carrier r /\ pr x = f l) IN
              ring_carrier (product_ring Ls (\l. r)) /\
            RESTRICTION Ls
              (\l. pr (RESTRICTION Ls
                         (\l. @x. x IN ring_carrier r /\ pr x = f l) l)) = f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PRODUCT_RING; IN_CARTESIAN_PRODUCT]) THEN
  SUBGOAL_THEN
   `!l:L. l IN Ls
          ==> (@x. x IN ring_carrier r /\ (pr:R->K) x = (f:L->K) l) IN
                ring_carrier r /\
              pr (@x. x IN ring_carrier r /\ pr x = f l) = f l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT];
    TRANS_TAC EQ_TRANS `RESTRICTION Ls (f:L->K)` THEN ASM_SMT_TAC[RESTRICTION_EXTENSION;
      RESTRICTION; RESTRICTION_FIXPOINT; IN]]);;

let RH_TRANSFER_SPECTRA_PHI_HOM = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec j.
        rh_transfer_spectra r k pr Ls m rb label spec /\
        ring_ideal rb j /\
        (!x. x IN j <=> x IN ring_carrier rb /\ spec m x = {}) /\
        (!z. z IN ring_carrier k ==> ?x. x IN ring_carrier r /\ pr x = z)
        ==> ring_homomorphism (product_ring Ls (\l. k),quotient_ring rb j)
              (\f. ring_coset rb j
                     (label (RESTRICTION Ls
                              (\l. @x. x IN ring_carrier r /\ pr x = f l))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TRANSFER_SPECTRA_HOM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TRANSFER_SPECTRA_PR) THEN
  MP_TAC(ISPECL
   [`product_ring Ls (\l:L. (r:R ring))`; `product_ring Ls (\l:L. (k:K ring))`;
    `quotient_ring (rb:B ring) j`;
    `\f1. ring_coset (rb:B ring) j ((label:(L->R)->B) f1)`;
    `\f1:L->R. RESTRICTION (Ls:L->bool) (\l. (pr:R->K) (f1 l))`;
    `\f:L->K. RESTRICTION (Ls:L->bool)
                (\l. @x. x IN ring_carrier r /\ (pr:R->K) x = f l)`]
   RH_TRANSFER_SPECTRA_FACTOR_HOM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\f1. ring_coset (rb:B ring) j ((label:(L->R)->B) f1)) =
      ring_coset rb j o label`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_RING_COSET];
    MATCH_MP_TAC RH_TRANSFER_SPECTRA_PR_HOM THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `f:L->K` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_TRANSFER_SPECTRA_LIFT THEN EXISTS_TAC `k:K ring` THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RESTRICTION_EXTENSION; RH_TRANSFER_SPECTRA_FIBER]]);;

let RH_TRANSFER_SPECTRA_SPLIT_ALL = prove
 (`!(r:R ring) (Ls:L->bool) (rb:B ring) label spec.
        (!u b. &0 <= b
               ==> ?rel. rh_transfer_spectra_split r Ls rb label spec u b rel)
        ==> !u t. ?rel. rh_transfer_spectra_split r Ls rb label spec u t rel`,
  ASM_SMT_TAC[RH_TRANSFER_SPECTRA_SPLIT_REVERSE]);;

let RH_TRANSFER_SPECTRA_SPLIT_DEC = prove
 (`!(r:R ring) (Ls:L->bool) (rb:B ring) label spec u b rel.
        rh_transfer_spectra_split r Ls rb label spec u b rel
        ==> ?d. !x. x IN ring_carrier rb
                    ==> d x IN ring_carrier rb /\ rel (d x) (ring_sub rb x (d x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:B. ?y. x IN ring_carrier rb
              ==> y IN ring_carrier rb /\ rel y (ring_sub rb x y)`
  MP_TAC THENL
   [X_GEN_TAC `x:B` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
                GEN_REWRITE_RULE I [rh_transfer_spectra_split]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `y:B` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_RULE `ring_sub r (ring_add r y z) y = z:B`];
    REWRITE_TAC[SKOLEM_THM]]);;

let RH_TRANSFER_SPECTRA_SPLIT_UNIQUE = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec u b rel
    y z y' z'.
        rh_transfer_spectra r k pr Ls m rb label spec /\
        rh_transfer_spectra_split r Ls rb label spec u b rel /\
        y IN ring_carrier rb /\ z IN ring_carrier rb /\
        y' IN ring_carrier rb /\ z' IN ring_carrier rb /\
        rel y z /\ rel y' z' /\
        spec m (ring_sub rb (ring_add rb y z) (ring_add rb y' z')) = {}
        ==> spec m (ring_sub rb y y') = {} /\ spec m (ring_sub rb z z') = {}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `k:K ring`; `pr:R->K`; `Ls:L->bool`; `m:num`;
                 `rb:B ring`; `label:(L->R)->B`;
                 `spec:num->B->momentum->bool`; `u:real^2`; `b:real`;
                 `rel:B->B->bool`; `y:B`; `z:B`; `y':B`; `z':B`]
        RH_TRANSFER_SPECTRA_SPLIT_SUB) THEN
  ASM_SMT_TAC[rh_transfer_spectra_split; RING_SUB;
    RING_RULE `ring_add r (ring_sub r y y1) (ring_sub r z z1) = ring_sub r (ring_add r y z)
    (ring_add r y1 z1):B`]);;

let RH_TRANSFER_SPECTRA_SPLIT_COSET = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec u b rel j
    y z y' z'.
        rh_transfer_spectra r k pr Ls m rb label spec /\
        rh_transfer_spectra_split r Ls rb label spec u b rel /\
        ring_ideal rb j /\
        (!x. x IN j <=> x IN ring_carrier rb /\ spec m x = {}) /\
        y IN ring_carrier rb /\ z IN ring_carrier rb /\
        y' IN ring_carrier rb /\ z' IN ring_carrier rb /\
        rel y z /\ rel y' z' /\
        ring_coset rb j (ring_add rb y z) = ring_coset rb j (ring_add rb y' z')
        ==> ring_coset rb j y = ring_coset rb j y' /\
            ring_coset rb j z = ring_coset rb j z'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rb:B ring`; `j:B->bool`; `m:num`;
                 `spec:num->B->momentum->bool`]
        RH_TRANSFER_SPECTRA_COSET_EQ) THEN
  DISCH_TAC THEN
  UNDISCH_TAC `ring_coset rb j (ring_add rb y z) =
               ring_coset rb j (ring_add rb y' (z':B))` THEN
  ASM_SIMP_TAC[RING_ADD] THEN ASM_SMT_TAC[RH_TRANSFER_SPECTRA_SPLIT_UNIQUE]);;

let RH_TRANSFER_SPECTRA_MODULE_HOM = prove
 (`!(k:K ring) (A:Y ring) alg L.
        module_homomorphism k
          (algebra_module (k,A) alg,algebra_module (k,A) alg) L <=>
        (!x. x IN ring_carrier A ==> L x IN ring_carrier A) /\
        (!x y. x IN ring_carrier A /\ y IN ring_carrier A
               ==> L (ring_add A x y) = ring_add A (L x) (L y)) /\
        (!a x. a IN ring_carrier k /\ x IN ring_carrier A
               ==> L (ring_mul A (alg a) x) = ring_mul A (alg a) (L x))`,
  REWRITE_TAC[module_homomorphism; algebra_module; GROUP_HOMOMORPHISM;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  SMT_TAC[]);;

let RH_TRANSFER_SPECTRA_SPLIT_MODULE = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec j
    (alg:K->(B->bool)) (spec':num->(B->bool)->momentum->bool) u t rel.
        rh_transfer_spectra r k pr Ls m rb label spec /\
        ring_ideal rb j /\
        (!x. x IN j <=> x IN ring_carrier rb /\ spec m x = {}) /\
        rh_transfer_spectra_split r Ls rb label spec u t rel /\
        (!c. c IN ring_carrier k
             ==> ?c'. c' IN ring_carrier r /\
                      alg c = ring_coset rb j (label (RESTRICTION Ls (\l. c')))) /\
        (!i x. x IN ring_carrier rb ==> spec' i (ring_coset rb j x) = spec i x)
        ==> ?L R. module_homomorphism k
                    (algebra_module (k,quotient_ring rb j) alg,
                     algebra_module (k,quotient_ring rb j) alg) L /\
                  module_homomorphism k
                    (algebra_module (k,quotient_ring rb j) alg,
                     algebra_module (k,quotient_ring rb j) alg) R /\
                  (!x. x IN ring_carrier (quotient_ring rb j)
                       ==> ring_add (quotient_ring rb j) (L x) (R x) = x) /\
                  (!i x. x IN ring_carrier (quotient_ring rb j)
                         ==> spec' i (L x) SUBSET
                             spec' i x INTER
                             {P | lib_ereal_le (rh_momentum_coord P u)
                                               (lib_ereal t)}) /\
                  (!i x. x IN ring_carrier (quotient_ring rb j)
                         ==> spec' i (R x) SUBSET
                             spec' i x INTER
                             {P | lib_ereal_le (lib_ereal t)
                                               (rh_momentum_coord P u)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TRANSFER_SPECTRA_HOM) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `d:B->B` o MATCH_MP RH_TRANSFER_SPECTRA_SPLIT_DEC) THEN
  SUBGOAL_THEN
   `!y z w. y IN ring_carrier rb /\ z IN ring_carrier rb /\
            w IN ring_carrier rb /\ (rel:B->B->bool) y z /\
            ring_coset rb j (ring_add rb y z) = ring_coset rb j w
            ==> ring_coset rb j ((d:B->B) w) = ring_coset rb j y /\
                ring_coset rb j (ring_sub rb w (d w)) = ring_coset rb j z`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`u:real^2`; `t:real`; `rel:B->B->bool`; `j:B->bool`; `(d:B->B) w`;
      `ring_sub rb w ((d:B->B) w)`; `y:B`; `z:B`] o
      MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TRANSFER_SPECTRA_SPLIT_COSET)) THEN
    ASM_SIMP_TAC[RING_SUB; RING_RULE `ring_add r y (ring_sub r x y) = x:B`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier rb
          ==> ring_coset rb j ((d:B->B) (@y. y IN ring_carrier rb /\
                                   ring_coset rb j y = ring_coset rb j x)) =
              ring_coset rb j (d x) /\
              ring_coset rb j
               (ring_sub rb (@y. y IN ring_carrier rb /\
                                 ring_coset rb j y = ring_coset rb j x)
                  (d (@y. y IN ring_carrier rb /\
                          ring_coset rb j y = ring_coset rb j x))) =
              ring_coset rb j (ring_sub rb x (d x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ABBREV_TAC `x' = @y. y IN ring_carrier rb /\
                         ring_coset rb j y = ring_coset rb j (x:B)` THEN
    SUBGOAL_THEN `(x':B) IN ring_carrier rb /\
                  ring_coset rb j x' = ring_coset rb j x`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB;
      RING_RULE `ring_add r y (ring_sub r x y) = x:B`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:B. x IN ring_carrier rb /\ y IN ring_carrier rb
            ==> ring_coset rb j ((d:B->B) (ring_add rb x y)) =
                ring_coset rb j (ring_add rb (d x) (d y)) /\
                ring_coset rb j (ring_sub rb (ring_add rb x y)
                                   (d (ring_add rb x y))) =
                ring_coset rb j (ring_add rb (ring_sub rb x (d x))
                                             (ring_sub rb y (d y)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_RULE
     `ring_add r (ring_add r a b) (ring_add r (ring_sub r x a) (ring_sub r y b)) =
      ring_add r x y:B`] THEN
    ASM_SMT_TAC[rh_transfer_spectra_split; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(c:R) (x:B). c IN ring_carrier r /\ x IN ring_carrier rb
            ==> ring_coset rb j
                  ((d:B->B) (ring_mul rb (label (RESTRICTION Ls (\l:L. c))) x)) =
                ring_coset rb j
                  (ring_mul rb (label (RESTRICTION Ls (\l:L. c))) (d x)) /\
                ring_coset rb j
                  (ring_sub rb (ring_mul rb (label (RESTRICTION Ls (\l:L. c))) x)
                     (d (ring_mul rb (label (RESTRICTION Ls (\l:L. c))) x))) =
                ring_coset rb j
                  (ring_mul rb (label (RESTRICTION Ls (\l:L. c)))
                     (ring_sub rb x (d x)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(label:(L->R)->B) (RESTRICTION Ls (\l:L. c)) IN ring_carrier rb`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT];
      ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; GSYM RING_ADD_LDISTRIB;
                 RING_RULE `ring_add r a (ring_sub r x a) = x:B`] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
                GEN_REWRITE_RULE I [rh_transfer_spectra_split]) THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:R. c IN ring_carrier r ==> (label:(L->R)->B) (RESTRICTION Ls (\l:L. c)) IN ring_carrier rb` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  EXISTS_TAC `\X:B->bool. ring_coset rb j ((d:B->B) (@y. y IN ring_carrier rb /\ ring_coset rb j y = X))` THEN
  EXISTS_TAC `\X:B->bool. ring_coset rb j (ring_sub rb (@y. y IN ring_carrier rb /\ ring_coset rb j y = X) ((d:B->B) (@y. y IN ring_carrier rb /\ ring_coset rb j y = X)))` THEN
  ASM_SIMP_TAC[RH_TRANSFER_SPECTRA_MODULE_HOM; CONJUNCT1 QUOTIENT_RING] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_ADD; RING_ADD; RING_SUB] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `c:R` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o
                C MATCH_MP (ASSUME `(a:K) IN ring_carrier k`)) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_MUL; RING_MUL];
    ASM_SMT_TAC[RING_SUB];
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `c:R` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o
                C MATCH_MP (ASSUME `(a:K) IN ring_carrier k`)) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_MUL; RING_MUL; RING_SUB];
    ASM_SIMP_TAC[RING_RULE `ring_add r a (ring_sub r x a) = x:B`];
    ASM_SMT_TAC[rh_transfer_spectra_split];
    ASM_SMT_TAC[rh_transfer_spectra_split; RING_SUB]]);;

let RH_TRANSFER_SPECTRA_DESCEND = prove
 (`!(r:R ring) (k:K ring) pr (Ls:L->bool) m (rb:B ring) label spec.
        rh_transfer_spectra r k pr Ls m rb label spec /\
        (!z. z IN ring_carrier k ==> ?x. x IN ring_carrier r /\ pr x = z) /\
        (!i x. x IN ring_carrier rb
               ==> closed_in rh_momentum_topology (spec i x)) /\
        rh_transfer_spectra_product rb spec /\
        (!u b. &0 <= b
               ==> ?rel. rh_transfer_spectra_split r Ls rb label spec u b rel)
        ==> ?(A:(B->bool) ring) (alg:K->(B->bool))
             (spec':num->(B->bool)->momentum->bool) (phi:(L->K)->(B->bool)).
               rh_spectral_algebra k m A alg spec' /\
               ring_homomorphism (product_ring Ls (\l. k),A) phi /\
               (!c. c IN ring_carrier k
                    ==> phi (RESTRICTION Ls (\l. c)) = alg c) /\
               (!i f. f IN ring_carrier (product_ring Ls (\l. r))
                      ==> spec' i (phi (RESTRICTION Ls (\l. pr (f l)))) =
                          spec i (label f))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TRANSFER_SPECTRA_HOM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TRANSFER_SPECTRA_PR) THEN
  MP_TAC(SPEC_ALL RH_TRANSFER_SPECTRA_NULL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `j = rh_transfer_spectra_null_ideal (rb:B ring) m
                    (spec:num->B->momentum->bool)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!x:B. x IN j <=> x IN ring_carrier rb /\ (spec:num->B->momentum->bool) m x = {}`
  ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[rh_transfer_spectra_null_ideal; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_TRANSFER_SPECTRA_PHI_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ph = \f:L->K. ring_coset (rb:B ring) j
                      ((label:(L->R)->B) (RESTRICTION Ls
                         (\l. @x. x IN ring_carrier r /\ (pr:R->K) x = f l)))` THEN
  DISCH_TAC THEN
  ABBREV_TAC `alg = \c:K. (ph:(L->K)->(B->bool)) (RESTRICTION (Ls:L->bool) (\l. c))` THEN
  ABBREV_TAC `sp = \i (X:B->bool). (spec:num->B->momentum->bool) i
                     (@x. x IN ring_carrier rb /\ ring_coset rb j x = X)` THEN
  SUBGOAL_THEN
   `!i x:B. x IN ring_carrier rb
            ==> (sp:num->(B->bool)->momentum->bool) i (ring_coset rb j x) =
                spec i x`
  ASSUME_TAC THENL
   [EXPAND_TAC "sp" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RH_TRANSFER_SPECTRA_COSET_SELECT THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:K. c IN ring_carrier k
          ==> ?c'. c' IN ring_carrier r /\
                   (alg:K->(B->bool)) c =
                   ring_coset rb j ((label:(L->R)->B) (RESTRICTION Ls (\l. c')))`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(@x. x IN ring_carrier r /\ (pr:R->K) x = c) IN ring_carrier r /\
      pr (@x. x IN ring_carrier r /\ pr x = c) = c`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `@x. x IN ring_carrier r /\ (pr:R->K) x = c` THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["alg"; "ph"] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,quotient_ring rb j) (alg:K->(B->bool))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(alg:K->(B->bool)) = ph o (\c. RESTRICTION (Ls:L->bool) (\l. c))`
    SUBST1_TAC THENL
     [EXPAND_TAC "alg" THEN REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_COMPOSE; RH_TRANSFER_SPECTRA_DIAG_HOM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(u:real^2) (t:real).
        ?L R. module_homomorphism (k:K ring)
                (algebra_module (k,quotient_ring (rb:B ring) j) alg,
                 algebra_module (k,quotient_ring rb j) alg) L /\
              module_homomorphism k
                (algebra_module (k,quotient_ring rb j) alg,
                 algebra_module (k,quotient_ring rb j) alg) R /\
              (!x. x IN ring_carrier (quotient_ring rb j)
                   ==> ring_add (quotient_ring rb j) (L x) (R x) = x) /\
              (!i x. x IN ring_carrier (quotient_ring rb j)
                     ==> (sp:num->(B->bool)->momentum->bool) i (L x) SUBSET
                         sp i x INTER
                         {P | lib_ereal_le (rh_momentum_coord P u)
                                           (lib_ereal t)}) /\
              (!i x. x IN ring_carrier (quotient_ring rb j)
                     ==> sp i (R x) SUBSET
                         sp i x INTER
                         {P | lib_ereal_le (lib_ereal t)
                                           (rh_momentum_coord P u)})`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(SPEC_ALL RH_TRANSFER_SPECTRA_SPLIT_ALL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `rel:B->B->bool` o SPECL [`u:real^2`; `t:real`]) THEN
    MATCH_MP_TAC RH_TRANSFER_SPECTRA_SPLIT_MODULE THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`quotient_ring (rb:B ring) j`; `alg:K->(B->bool)`;
    `sp:num->(B->bool)->momentum->bool`; `ph:(L->K)->(B->bool)`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [(REWRITE_TAC[rh_spectral_algebra] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_transfer_spectra]) THEN
  ASM_REWRITE_TAC[]) THEN
    (ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC;
       QUOTIENT_RING_0; QUOTIENT_RING_1; QUOTIENT_RING_ADD; QUOTIENT_RING_MUL; RING_ADD; RING_MUL;
       RING_1]) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_COSET_EQ_IDEAL];
      X_GEN_TAC `i:num` THEN X_GEN_TAC `c:K` THEN DISCH_TAC THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_ASSUM(X_CHOOSE_THEN `c':R` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o
                  C MATCH_MP (ASSUME `(c:K) IN ring_carrier k`)) THEN
      SUBGOAL_THEN `(label:(L->R)->B) (RESTRICTION Ls (\l:L. c')) IN ring_carrier rb`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT];
        ALL_TAC] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_MUL; RING_MUL];
      ASM_SMT_TAC[rh_transfer_spectra_product]];
    EXPAND_TAC "alg" THEN REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(ph:(L->K)->(B->bool)) (RESTRICTION Ls (\l. (pr:R->K) ((f:L->R) l))) =
      ring_coset rb j ((label:(L->R)->B) f)`
    SUBST1_TAC THENL
     [EXPAND_TAC "ph" THEN
      SUBGOAL_THEN
       `!l:L. l IN Ls
              ==> (@x. x IN ring_carrier r /\ (pr:R->K) x = pr ((f:L->R) l)) IN
                    ring_carrier r /\
                  pr (@x. x IN ring_carrier r /\ pr x = pr (f l)) = pr (f l)`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT];
        ALL_TAC] THEN
      MATCH_MP_TAC RH_TRANSFER_SPECTRA_FIBER THEN
      MAP_EVERY EXISTS_TAC [`r:R ring`; `k:K ring`; `pr:R->K`; `Ls:L->bool`;
                            `m:num`; `spec:num->B->momentum->bool`] THEN
      ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION];
      ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER]]]);;
