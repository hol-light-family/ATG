(* ========================================================================= *)
(* The public constants of the probe calculus (prefix beal_pc_; the          *)
(* constants of the internal model have the prefix beal_pci_): worlds,       *)
(* probes and readings of a series, with their orders and operations, and,   *)
(* so that the whole public vocabulary is in one file, beal_pc_read_left,    *)
(* beal_pc_read_right, beal_pc_probe_of_body, beal_pc_read_realizes,         *)
(* beal_pc_probe_pack, beal_pc_read_pack. Everything above the probe         *)
(* calculus uses these constants and the laws of the five law files          *)
(* (Beal/beal_probe_calculus_reading_laws.ml, _shift.ml, _tensor_action.ml,  *)
(* _identities.ml, _pack.ml), nothing else.                                  *)
(*                                                                           *)
(*   worlds    beal_pc_world L W (W is a world of the series L),             *)
(*             beal_pc_world_typed L W si x, beal_pc_world_at_seq L W s x,   *)
(*             beal_pc_world_at L W a x (values in any type),                *)
(*             beal_pc_world_assigns L W A x, beal_pc_world_has W P x,       *)
(*             beal_pc_world_sees W R x (both P W x),                        *)
(*             beal_pc_world_shift_seq W s, beal_pc_world_shift W a          *)
(*   values    x:beal_val, typed by beal_pc_val                              *)
(*   probes    P:beal_probe with beal_pc_probe L si X P;                     *)
(*             the order and the lattice operations beal_pc_probe_le P Q,    *)
(*             beal_pc_probe_sup P Q, beal_pc_probe_inf X P Q,               *)
(*             beal_pc_probe_fsup d P, beal_pc_probe_finf X d P;             *)
(*             beal_pc_probe_len L si X P, beal_pc_probe_defect L si X P Q,  *)
(*             beal_pc_probe_cap L si X P a, beal_pc_probe_tap_seq L si X s, *)
(*             beal_pc_probe_tap L si X a,                                   *)
(*             beal_pc_probe_shift_seq L si X P s,                           *)
(*             beal_pc_probe_shift L si X P a,                               *)
(*             beal_pc_probe_pull L si X Y P a f,                            *)
(*             beal_pc_probe_transfer L si X Y Q f P,                        *)
(*             beal_pc_probe_pi L si J Y Q, beal_pc_probe_prod L si X Y P Q, *)
(*             beal_pc_probe_res L si X P sj,                                *)
(*             beal_pc_probe_focus L sj X P si a,                            *)
(*             beal_pc_probe_mask L si X sj a b,                             *)
(*             beal_pc_probe_close L si X P Q d,                             *)
(*             beal_pc_probe_read L si Y A P f                               *)
(*   readings  R:beal_probe with beal_pc_read L A R;                         *)
(*             the order, the sup and the bottom element                     *)
(*             beal_pc_read_le R S, beal_pc_read_sup R S,                    *)
(*             beal_pc_read_bot L A, beal_pc_read_fsup L A d R;              *)
(*             beal_pc_read_cost L A R, beal_pc_read_tap_seq L A s f,        *)
(*             beal_pc_read_tap L A a f, beal_pc_read_comap L A B R f,       *)
(*             beal_pc_read_raise L A R t, beal_pc_read_bound L A R S d,     *)
(*             beal_pc_read_ub L A R S d,                                    *)
(*             beal_pc_read_interp L A t R0 R1 Rm,                           *)
(*             beal_pc_read_left L A B R, beal_pc_read_right L A B S         *)
(*   bodies    beal_pc_probe_of_body L si X b, beal_pc_read_realizes L A R b *)
(*   packing   beal_pc_probe_pack u v lab si X P,                            *)
(*             beal_pc_read_pack u v lab A R                                 *)
(* (The series (the type beal_series, beal_pc_series), the typing            *)
(* predicates beal_pc_groups, beal_pc_envs, beal_pc_val and the operations   *)
(* on world values: Beal/beal_probe_calculus_series.ml; beal_pc_good,        *)
(* beal_pc_valid: _validity.ml; beal_pc_series_pack: _series_products.ml;    *)
(* the sector predicates beal_cone_sector_apart, _split, _partition,         *)
(* _bisect: _sector.ml, _partition.ml. All are loaded by this file.)         *)
(*                                                                           *)
(* Encoding. The series is L:beal_series, the pair of the net and the        *)
(* family of price models. Samples and worlds are two opaque types; the      *)
(* validity of a world of a series is the predicate beal_pc_world L W. A     *)
(* probe and a reading are normalized predicates on worlds and values        *)
(* (false outside the worlds of the series and the typed values), so that    *)
(* equality of probes and of readings is equality of predicates. A constant  *)
(* of the internal model appears here in one line: the internal constant     *)
(* beal_pci_... at FST L, SND L. The others (beal_pc_world_at,               *)
(* beal_pc_world_shift, beal_pc_probe_defect, _tap, _cap, _shift, _mask,     *)
(* _close, beal_pc_read_tap, _bound, _left, _right) are defined from public  *)
(* constants. The order, sup, inf, bot and the finite sups and infs are      *)
(* those of the predicates; the internal theorems BEAL_PCI_WORLD_HAS_SUP,    *)
(* _HAS_INF, _SEES_SUP, _SEES_BOT say that on probes and readings they are   *)
(* those of the model. beal_pc_probe_len, beal_pc_read_cost,                 *)
(* beal_pc_probe_defect, beal_pc_probe_cap are sequences I->real, defined    *)
(* up to beal_asym_eq. The series L, the sector si, the groups X and the     *)
(* environments A are explicit arguments.                                    *)
(* Theorems: BEAL_PC_PROBE_NORMAL, BEAL_PC_READ_NORMAL (the normalization,   *)
(* proved from the definitions of the model), BEAL_PC_PROBE_NORMAL_HAS,      *)
(* BEAL_PC_READ_NORMAL_SEES (the same with beal_pc_world_has and             *)
(* beal_pc_world_sees).                                                      *)
(* The internal constants (beal_pci_...) occur in the files                  *)
(* Beal/beal_probe_calculus_*.ml only.                                       *)
(* Inputs: Beal/beal_probe_calculus_series.ml, _read_bridge.ml,              *)
(* _probe_products.ml; they load the whole internal model and the public     *)
(* files below this one.                                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_series.ml";;
needs "Beal/beal_probe_calculus_read_bridge.ml";;
needs "Beal/beal_probe_calculus_probe_products.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Worlds.                                                                   *)
(* ------------------------------------------------------------------------- *)

let beal_pc_world = new_definition
 `beal_pc_world (L:beal_series) (W:beal_pc_world) <=>
    beal_pci_world (FST L) (SND L) W`;;

let beal_pc_world_typed = new_definition
 `beal_pc_world_typed (L:beal_series) (W:beal_pc_world) (si:beal_sector)
                      (x:I->beal_pc_samples->B) <=>
    beal_pci_world_typed (FST L) (SND L) W si x`;;

let beal_pc_world_at_seq = new_definition
 `beal_pc_world_at_seq (L:beal_series) (W:beal_pc_world) (s:I->real^2)
                       (x:I->beal_pc_samples->B) <=>
    beal_pci_world_at_seq (FST L) (SND L) W s x`;;

let beal_pc_world_at = new_definition
 `beal_pc_world_at (L:beal_series) (W:beal_pc_world) (a:real^2)
                   (x:I->beal_pc_samples->B) <=>
    beal_pc_world_at_seq L W (\i. a) x`;;

let beal_pc_world_assigns = new_definition
 `beal_pc_world_assigns (L:beal_series) (W:beal_pc_world) (A:I->beal_env)
                        (x:beal_val) <=>
    beal_pci_world_assigns (FST L) (SND L) W A x`;;

let beal_pc_world_has = new_definition
 `beal_pc_world_has (W:beal_pc_world) (P:beal_probe) (x:beal_val) <=> P W x`;;

let beal_pc_world_sees = new_definition
 `beal_pc_world_sees (W:beal_pc_world) (R:beal_probe) (x:beal_val) <=> R W x`;;

let beal_pc_world_shift_seq = new_definition
 `beal_pc_world_shift_seq (W:beal_pc_world) (s:I->real^2) =
    beal_pci_world_shift_seq W s`;;

let beal_pc_world_shift = new_definition
 `beal_pc_world_shift (W:beal_pc_world) (a:real^2) =
    beal_pc_world_shift_seq W (\i. a)`;;

(* ------------------------------------------------------------------------- *)
(* Probes: the type, the lattice operations.                                 *)
(* ------------------------------------------------------------------------- *)

let beal_pc_probe = new_definition
 `beal_pc_probe (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                (P:beal_probe) <=>
    beal_pci_probe (FST L) (SND L) si X P`;;

let beal_pc_probe_le = new_definition
 `beal_pc_probe_le (P:beal_probe) (Q:beal_probe) <=> !W x. Q W x ==> P W x`;;

let beal_pc_probe_sup = new_definition
 `beal_pc_probe_sup (P:beal_probe) (Q:beal_probe) =
    \(W:beal_pc_world) (x:beal_val). P W x /\ Q W x`;;

let beal_pc_probe_inf = new_definition
 `beal_pc_probe_inf (X:I->(idx)group) (P:beal_probe) (Q:beal_probe) =
    \(W:beal_pc_world) (x:beal_val).
        beal_pc_val (\i. group_carrier (X i)) x /\
        ?y. P W y /\ Q W (beal_pc_val_sub X x y)`;;

let beal_pc_probe_fsup = new_definition
 `beal_pc_probe_fsup (d:B->bool) (P:B->beal_probe) =
    \(W:beal_pc_world) (x:beal_val). !j. j IN d ==> P j W x`;;

(* The finite inf of the probes P j for X (j in d, d nonempty), with the     *)
(* pointwise sum beal_pc_val_sum of Beal/beal_probe_calculus_series.ml.      *)
let beal_pc_probe_finf = new_definition
 `beal_pc_probe_finf (X:I->(idx)group) (d:B->bool) (P:B->beal_probe) =
    \(W:beal_pc_world) (x:beal_val).
        beal_pc_val (\i. group_carrier (X i)) x /\
        ?y. (!j. j IN d ==> P j W (y j)) /\
            x = beal_pc_val_sum X d y`;;

(* ------------------------------------------------------------------------- *)
(* Probes: the operations.                                                   *)
(* ------------------------------------------------------------------------- *)

let beal_pc_probe_len = new_definition
 `beal_pc_probe_len (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                    (P:beal_probe) =
    beal_pci_probe_len (FST L) (SND L) si X P`;;

let beal_pc_probe_defect = new_definition
 `beal_pc_probe_defect (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                       (P:beal_probe) (Q:beal_probe) =
    \i. beal_pc_probe_len L si X (beal_pc_probe_sup P Q) i -
        beal_pc_probe_len L si X Q i`;;

let beal_pc_probe_tap_seq = new_definition
 `beal_pc_probe_tap_seq (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                        (s:I->real^2) =
    beal_pci_probe_tap_seq (FST L) (SND L) si X s`;;

let beal_pc_probe_tap = new_definition
 `beal_pc_probe_tap (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                    (a:real^2) =
    beal_pc_probe_tap_seq L si X (\i. a)`;;

let beal_pc_probe_cap = new_definition
 `beal_pc_probe_cap (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                    (P:beal_probe) (a:real^2) =
    \i. beal_pc_probe_len L si X P i -
        beal_pc_probe_len L si X (beal_pc_probe_tap L si X a) i`;;

let beal_pc_probe_shift_seq = new_definition
 `beal_pc_probe_shift_seq (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                          (P:beal_probe) (s:I->real^2) =
    beal_pci_probe_shift_seq (FST L) (SND L) si X P s`;;

let beal_pc_probe_shift = new_definition
 `beal_pc_probe_shift (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                      (P:beal_probe) (a:real^2) =
    beal_pc_probe_shift_seq L si X P (\i. a)`;;

(* The pull: P a probe for Y, f a homomorphism from X to Y; a probe for X *)
let beal_pc_probe_pull = new_definition
 `beal_pc_probe_pull (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                     (Y:I->(idx)group) (P:beal_probe) (a:real^2)
                     (f:I->idx->idx) =
    beal_pci_probe_pull (FST L) (SND L) si X Y P a f`;;

(* The transfer: Q a probe for Y, P a probe for X; a probe for Y *)
let beal_pc_probe_transfer = new_definition
 `beal_pc_probe_transfer (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                         (Y:I->(idx)group) (Q:beal_probe) (f:I->idx->idx)
                         (P:beal_probe) =
    beal_pci_probe_transfer (FST L) (SND L) si X Y Q f P`;;

(* The product of the probes Q j for Y j, j in J; J a finite set of idx *)
let beal_pc_probe_pi = new_definition
 `beal_pc_probe_pi (L:beal_series) (si:beal_sector) (J:idx->bool)
                   (Y:idx->I->(idx)group) (Q:idx->beal_probe) =
    beal_pci_probe_pi (FST L) (SND L) si J Y Q`;;

(* The product of P and Q: a probe for the product of X and Y *)
let beal_pc_probe_prod = new_definition
 `beal_pc_probe_prod (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                     (Y:I->(idx)group) (P:beal_probe) (Q:beal_probe) =
    beal_pci_probe_prod (FST L) (SND L) si X Y P Q`;;

(* The restriction: P a probe on the sector si; a probe on the sector sj *)
let beal_pc_probe_res = new_definition
 `beal_pc_probe_res (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                    (P:beal_probe) (sj:beal_sector) =
    beal_pci_probe_res (FST L) (SND L) si X P sj`;;

(* The focus: P a probe on the sector sj; a probe on the sector si *)
let beal_pc_probe_focus = new_definition
 `beal_pc_probe_focus (L:beal_series) (sj:beal_sector) (X:I->(idx)group)
                      (P:beal_probe) (si:beal_sector) (a:real^2) =
    beal_pci_probe_focus (FST L) (SND L) sj X P si a`;;

(* The mask: a probe on the sector si *)
let beal_pc_probe_mask = new_definition
 `beal_pc_probe_mask (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                     (sj:beal_sector) (a:real^2) (b:real^2) =
    beal_pc_probe_focus L sj X (beal_pc_probe_tap L sj X b) si a`;;

let beal_pc_probe_close = new_definition
 `beal_pc_probe_close (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                      (P:beal_probe) (Q:beal_probe) (d:I->real) <=>
    beal_asym_le (FST L) (beal_pc_probe_defect L si X P Q) d /\
    beal_asym_le (FST L) (beal_pc_probe_defect L si X Q P) d`;;

(* The reading of P: P a probe for Y, f i a map into Y i; a reading for A *)
let beal_pc_probe_read = new_definition
 `beal_pc_probe_read (L:beal_series) (si:beal_sector) (Y:I->(idx)group)
                     (A:I->beal_env) (P:beal_probe) (f:I->idx->idx) =
    beal_pci_probe_read (FST L) (SND L) si Y A P f`;;

(* ------------------------------------------------------------------------- *)
(* Readings: the type, the sup and the bottom element.                       *)
(* ------------------------------------------------------------------------- *)

let beal_pc_read = new_definition
 `beal_pc_read (L:beal_series) (A:I->beal_env) (R:beal_probe) <=>
    beal_pci_read (FST L) (SND L) A R`;;

let beal_pc_read_le = new_definition
 `beal_pc_read_le (R:beal_probe) (S:beal_probe) <=> !W x. S W x ==> R W x`;;

let beal_pc_read_sup = new_definition
 `beal_pc_read_sup (R:beal_probe) (S:beal_probe) =
    \(W:beal_pc_world) (x:beal_val). R W x /\ S W x`;;

let beal_pc_read_bot = new_definition
 `beal_pc_read_bot (L:beal_series) (A:I->beal_env) =
    \(W:beal_pc_world) (x:beal_val).
        beal_pc_world L W /\
        beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
        beal_pc_world_assigns L W A x`;;

let beal_pc_read_fsup = new_definition
 `beal_pc_read_fsup (L:beal_series) (A:I->beal_env) (d:B->bool)
                    (R:B->beal_probe) =
    \(W:beal_pc_world) (x:beal_val).
        beal_pc_read_bot L A W x /\ !j. j IN d ==> R j W x`;;

(* ------------------------------------------------------------------------- *)
(* Readings: the operations.                                                 *)
(* ------------------------------------------------------------------------- *)

let beal_pc_read_cost = new_definition
 `beal_pc_read_cost (L:beal_series) (A:I->beal_env) (R:beal_probe) =
    beal_pci_read_cost (FST L) (SND L) A R`;;

(* f is a family of maps with values in any type *)
let beal_pc_read_tap_seq = new_definition
 `beal_pc_read_tap_seq (L:beal_series) (A:I->beal_env) (s:I->real^2)
                       (f:I->idx->B) =
    beal_pci_read_tap_seq (FST L) (SND L) A s f`;;

let beal_pc_read_tap = new_definition
 `beal_pc_read_tap (L:beal_series) (A:I->beal_env) (a:real^2)
                   (f:I->idx->B) =
    beal_pc_read_tap_seq L A (\i. a) f`;;

(* The comap: R a reading for A, f i a map from B i to A i; a reading for B *)
let beal_pc_read_comap = new_definition
 `beal_pc_read_comap (L:beal_series) (A:I->beal_env) (B:I->beal_env)
                     (R:beal_probe) (f:I->idx->idx) =
    beal_pci_read_comap (FST L) (SND L) A B R f`;;

let beal_pc_read_raise = new_definition
 `beal_pc_read_raise (L:beal_series) (A:I->beal_env) (R:beal_probe)
                     (t:real) =
    beal_pci_read_raise (FST L) (SND L) A R t`;;

let beal_pc_read_bound = new_definition
 `beal_pc_read_bound (L:beal_series) (A:I->beal_env) (R:beal_probe)
                     (S:beal_probe) (d:I->real) <=>
    !T. beal_pc_read L A T
        ==> beal_asym_le (FST L)
              (beal_pc_read_cost L A (beal_pc_read_sup R T))
              (\i. beal_pc_read_cost L A (beal_pc_read_sup S T) i + d i)`;;

let beal_pc_read_ub = new_definition
 `beal_pc_read_ub (L:beal_series) (A:I->beal_env) (R:beal_probe)
                  (S:beal_probe) (d:I->real) <=>
    beal_pci_read_ub (FST L) (SND L) A R S d`;;

let beal_pc_read_interp = new_definition
 `beal_pc_read_interp (L:beal_series) (A:I->beal_env) (t:real)
                      (R0:beal_probe) (R1:beal_probe) (Rm:beal_probe) <=>
    beal_pci_read_interp (FST L) (SND L) A t R0 R1 Rm`;;

(* Left and right: readings for the products of the A i and B i *)
let beal_pc_read_left = new_definition
 `beal_pc_read_left (L:beal_series) (A:I->beal_env) (B:I->beal_env)
                    (R:beal_probe) =
    beal_pc_read_comap L A (\i. beal_cone_env_prod (A i) (B i)) R
                       (\i. ixfst)`;;

let beal_pc_read_right = new_definition
 `beal_pc_read_right (L:beal_series) (A:I->beal_env) (B:I->beal_env)
                     (S:beal_probe) =
    beal_pc_read_comap L B (\i. beal_cone_env_prod (A i) (B i)) S
                       (\i. ixsnd)`;;

(* ------------------------------------------------------------------------- *)
(* Bodies: beal_pc_probe_of_body, beal_pc_read_realizes.                     *)
(* ------------------------------------------------------------------------- *)

let beal_pc_probe_of_body = new_definition
 `beal_pc_probe_of_body (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                        (b:I->beal_body) =
    beal_pci_probe_of_body (FST L) (SND L) si X b`;;

let beal_pc_read_realizes = new_definition
 `beal_pc_read_realizes (L:beal_series) (A:I->beal_env) (R:beal_probe)
                        (b:I->beal_body) <=>
    beal_pci_read_realizes (FST L) (SND L) A R b`;;

(* ------------------------------------------------------------------------- *)
(* Packing: probes and readings of the series (v,lab i), for all i, packed   *)
(* into one of the series beal_pc_series_pack u v lab on the index type I#J. *)
(* ------------------------------------------------------------------------- *)

let beal_pc_probe_pack = new_definition
 `beal_pc_probe_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm)
                     (si:beal_sector) (X:I->J->(idx)group)
                     (P:I->beal_probe_j) =
    beal_pci_probe_pack u v lab si X P`;;

let beal_pc_read_pack = new_definition
 `beal_pc_read_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm)
                    (A:I->J->beal_env) (R:I->beal_probe_j) =
    beal_pci_read_pack u v lab A R`;;

(* ------------------------------------------------------------------------- *)
(* The normalization: a probe or a reading holds only at worlds of the       *)
(* series and at values in the carriers. Proved from the definitions of the  *)
(* model.                                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_PROBE_NORMAL = prove
 (`!(L:beal_series) si X P W x.
        beal_pc_probe L si X P /\ P W x
        ==> beal_pc_world L W /\
            beal_pc_val (\i. group_carrier (X i)) x /\
            beal_pc_world_typed L W si x`,
  ASM_SMT_TAC[beal_pc_probe; beal_pci_probe; beal_pc_world; beal_pc_val;
    beal_pc_world_typed; beal_pci_probe_mk]);;

let BEAL_PC_READ_NORMAL = prove
 (`!(L:beal_series) A R W x.
        beal_pc_read L A R /\ R W x
        ==> beal_pc_world L W /\
            beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
            beal_pc_world_assigns L W A x`,
  ASM_SMT_TAC[beal_pc_read; beal_pci_read; beal_pc_world; beal_pc_val;
    beal_pc_world_assigns; beal_pci_read_mk]);;

(* The same with beal_pc_world_has and beal_pc_world_sees                    *)
let BEAL_PC_PROBE_NORMAL_HAS = prove
 (`!(L:beal_series) si X P W x.
        beal_pc_probe L si X P /\ beal_pc_world_has W P x
        ==> beal_pc_world L W /\
            beal_pc_val (\i. group_carrier (X i)) x /\
            beal_pc_world_typed L W si x`,
  REWRITE_TAC[beal_pc_world_has] THEN MATCH_ACCEPT_TAC BEAL_PC_PROBE_NORMAL);;

let BEAL_PC_READ_NORMAL_SEES = prove
 (`!(L:beal_series) A R W x.
        beal_pc_read L A R /\ beal_pc_world_sees W R x
        ==> beal_pc_world L W /\
            beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
            beal_pc_world_assigns L W A x`,
  REWRITE_TAC[beal_pc_world_sees] THEN MATCH_ACCEPT_TAC BEAL_PC_READ_NORMAL);;

type_invention_error := false;;
