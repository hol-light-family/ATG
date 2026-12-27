(* ========================================================================= *)
(* Radial probe profiles (bounded nonnegative PL functions vanishing near    *)
(* the origin) and batches of probe requests (as defined in the ERH paper).  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - PL functions are the type pl of RH/rh_pressure_pl_basic.ml. That f     *)
(*    is a probe profile is the conjunction rh_probes_is_probe f:            *)
(*    nonnegative, bounded, and vanishing on some open ball around vec 0.    *)
(*  - Signals with values in Z/q are functions x:E->int (values meaningful   *)
(*    on a label set Es; see RH/rh_reflection_probes_depth.ml for the ring   *)
(*    of signals). A batch is a set X:((E->int)#pl)->bool, and               *)
(*    rh_probes_batch q Es is the set of the batches whose signals lie in    *)
(*    the ring of signals product_ring Es (\e. integer_mod_ring q). That a   *)
(*    batch is good (finite, its profiles probes) is rh_probes_good X.       *)
(*  - The single band of x and f is rh_probes_single_band Es Is x f for a    *)
(*    label set Es and an index set Is:I->bool; the component signal at a    *)
(*    is the canonical representative RESTRICTION Es (\e. x e a) in the      *)
(*    signal ring product_ring Es (\e. integer_mod_ring q) (EXTENSIONAL on   *)
(*    Es). RH_PROBES_GOOD_SINGLE_BAND assumes FINITE Is.                     *)
(*  - q is an argument only of rh_probes_batch: it types the values of the   *)
(*    signals.                                                               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "RH/rh_pressure_pl_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Probe profiles.                                                           *)
(* ------------------------------------------------------------------------- *)

let rh_probes_is_probe = new_definition
 `rh_probes_is_probe (f:pl) <=>
    (!P. &0 <= rh_pl_fun f P) /\
    (?c. !P. rh_pl_fun f P <= c) /\
    (?e. &0 < e /\ !P. norm P < e ==> rh_pl_fun f P = &0)`;;

let RH_PROBES_IS_PROBE_ZERO = prove
 (`!f:pl. rh_probes_is_probe f ==> rh_pl_fun f (vec 0) = &0`,
  ASM_SMT_TAC[rh_probes_is_probe; NORM_0]);;

let RH_PROBES_IS_PROBE_SMUL = prove
 (`!(f:pl) r.
        rh_probes_is_probe f /\ &0 <= r
        ==> rh_probes_is_probe (rh_pl_smul r f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_probes_is_probe; RH_PL_SMUL_APPLY] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL];
    EXISTS_TAC `r * c:real` THEN ASM_SIMP_TAC[REAL_LE_LMUL];
    EXISTS_TAC `e:real` THEN ASM_SIMP_TAC[REAL_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Batches, single bands and good batches.                                   *)
(* ------------------------------------------------------------------------- *)

let rh_probes_batch = new_definition
 `rh_probes_batch (q:num) (Es:E->bool) =
    {X:((E->int)#pl)->bool |
       !z. z IN X
           ==> FST z IN
               ring_carrier (product_ring Es (\e. integer_mod_ring q))}`;;

let rh_probes_single_band = new_definition
 `rh_probes_single_band (Es:E->bool) (Is:I->bool) (x:E->I->int) (f:pl) =
    IMAGE (\a. (RESTRICTION Es (\e. x e a),f)) Is`;;

let RH_PROBES_SINGLE_BAND_MEM = prove
 (`!(Es:E->bool) (Is:I->bool) (x:E->I->int) (f:pl) a.
        a IN Is
        ==> (RESTRICTION Es (\e. x e a),f) IN rh_probes_single_band Es Is x f`,
  REWRITE_TAC[rh_probes_single_band; IN_IMAGE] THEN MESON_TAC[]);;

let RH_PROBES_SINGLE_BAND_BATCH = prove
 (`!q (Es:E->bool) (Is:I->bool) (x:E->I->int) (f:pl).
        (!e a. e IN Es /\ a IN Is
               ==> x e a IN ring_carrier (integer_mod_ring q))
        ==> rh_probes_single_band Es Is x f IN rh_probes_batch q Es`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[rh_probes_batch; rh_probes_single_band; IN_ELIM_THM;
              FORALL_IN_IMAGE; PRODUCT_RING; cartesian_product] THEN
  ASM_SMT_TAC[IN; RESTRICTION_IN_EXTENSIONAL; RESTRICTION]);;

let RH_PROBES_BATCH_INSERT = prove
 (`!q (Es:E->bool) (X:((E->int)#pl)->bool) z.
        z INSERT X IN rh_probes_batch q Es <=>
        FST z IN ring_carrier (product_ring Es (\e. integer_mod_ring q)) /\
        X IN rh_probes_batch q Es`,
  REWRITE_TAC[rh_probes_batch; IN_ELIM_THM; FORALL_IN_INSERT]);;

let RH_PROBES_BATCH_UNION = prove
 (`!q (Es:E->bool) (X:((E->int)#pl)->bool) Y.
        X UNION Y IN rh_probes_batch q Es <=>
        X IN rh_probes_batch q Es /\ Y IN rh_probes_batch q Es`,
  REWRITE_TAC[rh_probes_batch; IN_ELIM_THM; FORALL_IN_UNION]);;

let RH_PROBES_BATCH_SUBSET = prove
 (`!q (Es:E->bool) (X:((E->int)#pl)->bool) Y.
        Y IN rh_probes_batch q Es /\ X SUBSET Y ==> X IN rh_probes_batch q Es`,
  REWRITE_TAC[rh_probes_batch; IN_ELIM_THM; SUBSET] THEN MESON_TAC[]);;

let rh_probes_good = new_definition
 `rh_probes_good (X:((E->int)#pl)->bool) <=>
    FINITE X /\ (!z. z IN X ==> rh_probes_is_probe (SND z))`;;

let RH_PROBES_GOOD_EMPTY = prove
 (`rh_probes_good ({}:((E->int)#pl)->bool)`,
  REWRITE_TAC[rh_probes_good; FINITE_EMPTY; NOT_IN_EMPTY]);;

let RH_PROBES_GOOD_INSERT = prove
 (`!(X:((E->int)#pl)->bool) z.
        rh_probes_good X /\ rh_probes_is_probe (SND z)
        ==> rh_probes_good (z INSERT X)`,
  REWRITE_TAC[rh_probes_good; FINITE_INSERT; IN_INSERT] THEN MESON_TAC[]);;

let RH_PROBES_GOOD_UNION = prove
 (`!X Y:((E->int)#pl)->bool.
        rh_probes_good X /\ rh_probes_good Y ==> rh_probes_good (X UNION Y)`,
  REWRITE_TAC[rh_probes_good; FINITE_UNION; IN_UNION] THEN MESON_TAC[]);;

let RH_PROBES_GOOD_SUBSET = prove
 (`!X Y:((E->int)#pl)->bool.
        rh_probes_good X /\ Y SUBSET X ==> rh_probes_good Y`,
  REWRITE_TAC[rh_probes_good] THEN MESON_TAC[FINITE_SUBSET; SUBSET]);;

let RH_PROBES_GOOD_SINGLE_BAND = prove
 (`!(Es:E->bool) (Is:I->bool) (x:E->I->int) (f:pl).
        FINITE Is /\ rh_probes_is_probe f
        ==> rh_probes_good (rh_probes_single_band Es Is x f)`,
  SIMP_TAC[rh_probes_good; rh_probes_single_band; FINITE_IMAGE;
           FORALL_IN_IMAGE]);;
