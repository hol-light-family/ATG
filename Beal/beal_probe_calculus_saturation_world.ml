(* ========================================================================= *)
(* Evaluation of world values in chart coordinates; worlds (a root chart and *)
(* an offset, an opaque type); the filter of the large charts of a world and *)
(* the eight world predicates (beal_pci_world_adm to beal_pci_world_free).   *)
(*                                                                           *)
(*   :beal_pc_world                    the type of worlds (the abbreviation  *)
(*                                     of (A,I)beal_pc_world), with the      *)
(*                                     bijections beal_pci_world_mk,         *)
(*                                     beal_pci_world_dest                   *)
(*   :beal_val                         I->beal_pc_samples->idx: the world    *)
(*                                     values in a family of finite types    *)
(*   :beal_probe                       beal_pc_world->beal_val->bool: the    *)
(*                                     type of the predicates of probes and  *)
(*                                     of readings; :beal_probe_j the same   *)
(*                                     on the index type J                   *)
(*   beal_pci_chart_section c i t      a sample that the projection of c     *)
(*                                     sends to t (chosen by @)              *)
(*   beal_pci_chart_eval c x           the world value x in chart            *)
(*                                     coordinates                           *)
(*   beal_pci_chart_recovers u c x     eventually x is recovered from its    *)
(*                                     evaluation in c                       *)
(*   beal_pci_chart_lift c x           a value on the chart as a world value *)
(*   beal_pci_world_root W, beal_pci_world_offset W                          *)
(*                                     the two components of a world         *)
(*   beal_pci_world u L W              the root is a chart of the series     *)
(*   beal_pci_world_of_ctx G           the world of a context: its root      *)
(*                                     chart, the offset 0                   *)
(*   beal_pci_world_shift_seq W s, beal_pci_world_shift W a                  *)
(*                                     W with the offset shifted by a        *)
(*                                     sequence s, by a constant a           *)
(*   beal_pci_world_generic G          the projection of the root chart of   *)
(*                                     beal_pci_world_of_ctx G               *)
(*   beal_pci_world_charts u L W p     p holds for all large charts of W     *)
(*   beal_pci_world_ctx L W c          the context of c shifted by the       *)
(*                                     offset of W                           *)
(*   beal_pci_world_adm u L W x        the large charts recover x            *)
(*   beal_pci_world_typed u L W si x, beal_pci_world_local u L W A x,        *)
(*   beal_pci_world_at_seq u L W s x, beal_pci_world_at u L W a x,           *)
(*   beal_pci_world_assigns u L W A x, beal_pci_world_supplies u L W X P x,  *)
(*   beal_pci_world_free u L W X b x   beal_pci_world_adm and, for all large *)
(*                                     charts c, the predicate of contexts   *)
(*                                     of the same name (beal_pci_ctx_typed, *)
(*                                     ..) at beal_pci_world_ctx L W c and   *)
(*                                     the evaluation of x in c              *)
(*                                                                           *)
(*   BEAL_PCI_WORLD_DEST_MK            the bijections of the opaque type     *)
(*   BEAL_PCI_WORLD_MK                 the components of a constructed world *)
(*   BEAL_PCI_WORLD_EQ                 equality of worlds                    *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with beal_asym_eq  *)
(* u, beal_asym_le u) are in the head of                                     *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - A world is the pair (root,offset), as an OPAQUE type:                   *)
(*   new_type_definition over beal_pci_chart#(I->real^2) with the trivial    *)
(*   predicate; the validity of a world of the series is beal_pci_world u L  *)
(*   W.                                                                      *)
(* - The filter of the large charts of a world is no object: that p c holds  *)
(*   for all large charts c is beal_pci_world_charts u L W p <=> there is a  *)
(*   chart c above the root with p d for all d above c. The charts above the *)
(*   root are directed (BEAL_PCI_CHART_DIAMOND in                            *)
(*   Beal/beal_probe_calculus_saturation_diamond.ml, where the filter        *)
(*   properties are proved).                                                 *)
(* - World values are functions x:I->beal_pc_samples->B; the family of value *)
(*   types is one HOL type B (idx when the values are in a family of finite  *)
(*   types, with membership as a hypothesis). beal_pci_world_typed,          *)
(*   beal_pci_world_at_seq, beal_pci_world_at take any B;                    *)
(*   beal_pci_world_assigns, beal_pci_world_supplies, beal_pci_world_free    *)
(*   take values in idx.                                                     *)
(* - The type abbreviations beal_val, beal_probe and beal_probe_j of the     *)
(*   probe interface are defined here, so that                               *)
(*   Beal/beal_probe_calculus_probe_basic.ml and                             *)
(*   Beal/beal_probe_calculus_read_logic.ml, which do not load each other,   *)
(*   both have them.                                                         *)
(* Inputs: Beal/beal_probe_calculus_saturation_chart.ml.                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 28 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_saturation_chart.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Evaluation in chart coordinates, worlds.                                  *)
(* ------------------------------------------------------------------------- *)

(* Worlds: the pairs (root chart, offset), as an OPAQUE type                 *)
(* (A,I)beal_pc_world; the validity of a world stays a predicate (a type     *)
(* of valid worlds would need a series as a parameter).                      *)
let BEAL_PCI_WORLD_TYBIJ = new_type_definition "beal_pc_world"
  ("beal_pci_world_mk","beal_pci_world_dest")
  (prove(`?W:beal_pci_chart#(I->real^2). T`,REWRITE_TAC[]));;

new_type_abbrev("beal_pc_world",
  snd(dest_fun_ty(type_of(mk_const("beal_pci_world_mk",[])))));;

(* World values in a family of finite types and the type of the predicates   *)
(* of probes and of readings; beal_probe_j is the same type for a series     *)
(* indexed by J                                                              *)
new_type_abbrev("beal_val", `:I->beal_pc_samples->idx`);;

new_type_abbrev("beal_probe", `:beal_pc_world->beal_val->bool`);;

new_type_abbrev("beal_probe_j",
  type_subst [`:J`,`:I`] `:beal_probe`);;

let beal_pci_chart_section = new_definition
 `beal_pci_chart_section (c:beal_pci_chart) (i:I) (t:idx) =
    @w. beal_pci_proj_map (beal_pci_chart_proj c) i w = t`;;

(* Evaluate a world value in chart coordinates *)
let beal_pci_chart_eval = new_definition
 `beal_pci_chart_eval (c:beal_pci_chart) (x:I->beal_pc_samples->B) =
    \i t. x i (beal_pci_chart_section c i t)`;;

let beal_pci_chart_recovers = new_definition
 `beal_pci_chart_recovers (u:(I)net) (c:beal_pci_chart)
                         (x:I->beal_pc_samples->B) <=>
    eventually
     (\i. !w. beal_pci_chart_eval c x i
                (beal_pci_proj_map (beal_pci_chart_proj c) i w) = x i w) u`;;

let beal_pci_chart_lift = new_definition
 `beal_pci_chart_lift (c:beal_pci_chart) (x:I->idx->B) =
    \i w. x i (beal_pci_proj_map (beal_pci_chart_proj c) i w)`;;

let beal_pci_world_root = new_definition
 `beal_pci_world_root (W:beal_pc_world) = FST(beal_pci_world_dest W)`;;

let beal_pci_world_offset = new_definition
 `beal_pci_world_offset (W:beal_pc_world) = SND(beal_pci_world_dest W)`;;

(* The validity of a world: the typing of the root *)
let beal_pci_world = new_definition
 `beal_pci_world (u:(I)net) (L:I->beal_pm) (W:beal_pc_world) <=>
    beal_pci_chart u L (beal_pci_world_root W)`;;

let beal_pci_world_of_ctx = new_definition
 `(beal_pci_world_of_ctx:beal_pci_ctx->beal_pc_world) G =
    beal_pci_world_mk(beal_pci_chart_root G,(\i. vec 0))`;;

let beal_pci_world_shift_seq = new_definition
 `beal_pci_world_shift_seq (W:beal_pc_world) (s:I->real^2) =
    beal_pci_world_mk
     (beal_pci_world_root W,(\i. beal_pci_world_offset W i + s i))`;;

(* The components of a constructed world, and equality of worlds *)
let BEAL_PCI_WORLD_DEST_MK = prove
 (`!r:beal_pci_chart#(I->real^2).
        beal_pci_world_dest (beal_pci_world_mk r) = r`,
  REWRITE_TAC[GSYM(CONJUNCT2 BEAL_PCI_WORLD_TYBIJ)]);;

let BEAL_PCI_WORLD_MK = prove
 (`!(c:beal_pci_chart) s.
        beal_pci_world_root (beal_pci_world_mk(c,s)) = c /\
        beal_pci_world_offset (beal_pci_world_mk(c,s)) = s`,
  REWRITE_TAC[beal_pci_world_root; beal_pci_world_offset;
              BEAL_PCI_WORLD_DEST_MK]);;

let BEAL_PCI_WORLD_EQ = prove
 (`!W W':beal_pc_world.
        W = W' <=> beal_pci_world_root W = beal_pci_world_root W' /\
                   beal_pci_world_offset W = beal_pci_world_offset W'`,
  ASM_SMT_TAC[beal_pci_world_root; beal_pci_world_offset;
    BEAL_PCI_WORLD_TYBIJ]);;

let beal_pci_world_shift = new_definition
 `beal_pci_world_shift (W:beal_pc_world) (a:real^2) =
    beal_pci_world_shift_seq W (\i. a)`;;

(* The projection of the root chart of beal_pci_world_of_ctx G *)
let beal_pci_world_generic = new_definition
 `beal_pci_world_generic (G:beal_pci_ctx) =
    beal_pci_proj_map
      (beal_pci_chart_proj (beal_pci_world_root (beal_pci_world_of_ctx G)))`;;

(* p c holds for all large charts c of W *)
let beal_pci_world_charts = new_definition
 `beal_pci_world_charts (u:(I)net) (L:I->beal_pm) (W:beal_pc_world)
                       (p:beal_pci_chart->bool) <=>
    ?c. beal_pci_chart_le u L (beal_pci_world_root W) c /\
        !d. beal_pci_chart_le u L c d ==> p d`;;

(* The context of the chart c in the world W *)
let beal_pci_world_ctx = new_definition
 `beal_pci_world_ctx (L:I->beal_pm) (W:beal_pc_world) (c:beal_pci_chart) =
    beal_pci_ctx_shift L (beal_pci_chart_ctx c) (beal_pci_world_offset W)`;;

let beal_pci_world_adm = new_definition
 `beal_pci_world_adm (u:(I)net) (L:I->beal_pm) (W:beal_pc_world)
                    (x:I->beal_pc_samples->B) <=>
    beal_pci_world_charts u L W (\c. beal_pci_chart_recovers u c x)`;;

let beal_pci_world_typed = new_definition
 `beal_pci_world_typed (u:(I)net) (L:I->beal_pm) (W:beal_pc_world)
                      (si:beal_sector) (x:I->beal_pc_samples->B) <=>
    beal_pci_world_adm u L W x /\
    beal_pci_world_charts u L W
      (\c. beal_pci_ctx_typed u (beal_pci_world_ctx L W c) si
             (beal_pci_chart_eval c x))`;;

let beal_pci_world_local = new_definition
 `beal_pci_world_local (u:(I)net) (L:I->beal_pm) (W:beal_pc_world)
                      (A:I->beal_env) (x:beal_val) <=>
    beal_pci_world_adm u L W x /\
    beal_pci_world_charts u L W
      (\c. beal_pci_ctx_local u (beal_pci_world_ctx L W c) A
             (beal_pci_chart_eval c x))`;;

let beal_pci_world_at_seq = new_definition
 `beal_pci_world_at_seq (u:(I)net) (L:I->beal_pm) (W:beal_pc_world)
                       (s:I->real^2) (x:I->beal_pc_samples->B) <=>
    beal_pci_world_adm u L W x /\
    beal_pci_world_charts u L W
      (\c. beal_pci_ctx_at u L (beal_pci_world_ctx L W c) s
             (beal_pci_chart_eval c x))`;;

let beal_pci_world_at = new_definition
 `beal_pci_world_at (u:(I)net) (L:I->beal_pm) (W:beal_pc_world)
                   (a:real^2) (x:I->beal_pc_samples->B) <=>
    beal_pci_world_at_seq u L W (\i. a) x`;;

let beal_pci_world_assigns = new_definition
 `beal_pci_world_assigns (u:(I)net) (L:I->beal_pm) (W:beal_pc_world)
                        (A:I->beal_env) (x:beal_val) <=>
    beal_pci_world_adm u L W x /\
    beal_pci_world_charts u L W
      (\c. beal_pci_ctx_assigns u L (beal_pci_world_ctx L W c) A
             (beal_pci_chart_eval c x))`;;

let beal_pci_world_supplies = new_definition
 `beal_pci_world_supplies (u:(I)net) (L:I->beal_pm) (W:beal_pc_world)
                         (X:I->(idx)group) (P:beal_pci_raw)
                         (x:beal_val) <=>
    beal_pci_world_adm u L W x /\
    beal_pci_world_charts u L W
      (\c. beal_pci_ctx_supplies u L X (beal_pci_world_ctx L W c) P
             (beal_pci_chart_eval c x))`;;

(* A body on the family X is free on a value *)
let beal_pci_world_free = new_definition
 `beal_pci_world_free (u:(I)net) (L:I->beal_pm) (W:beal_pc_world)
                     (X:I->idx->bool) (b:I->beal_body)
                     (x:beal_val) <=>
    beal_pci_world_adm u L W x /\
    beal_pci_world_charts u L W
      (\c. beal_pci_ctx_free u L (beal_pci_world_ctx L W c)
             (\i. beal_cone_body_comap (L i) (X i) (beal_pci_chart_car c i)
                    (b i) (beal_pci_chart_eval c x i)))`;;

type_invention_error := false;;
