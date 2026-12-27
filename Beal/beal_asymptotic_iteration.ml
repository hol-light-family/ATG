(* ========================================================================= *)
(* Iterated asymptotic quantities: the tensor of two ultrafilters (the first *)
(* is the outer one), the flattening pack of an iterated asymptotic quantity *)
(* and the embedding outer of the quantities that depend on the outer index  *)
(* alone.                                                                    *)
(*                                                                           *)
(* Inputs: Beal/beal_asymptotic.ml (the vocabulary, the tactic);             *)
(* Beal/beal_lib_nets.ml (beal_nets_curry: the tensor is the curried         *)
(* product of the two nets).                                                 *)
(*                                                                           *)
(*   the tensor of u and v             beal_asym_tensor u v : (I#J)net       *)
(*   pack of x                         beal_asym_pack x     (x:I->J->real)   *)
(*   outer of z                        beal_asym_outer z    (z:I->real)      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - An asymptotic quantity is a representative (Beal/beal_asymptotic.ml); a *)
(*   family of asymptotic quantities for v, indexed by I, is a family of     *)
(*   representatives x:I->J->real, and the relations x i <= y i, x i = y i,  *)
(*   x i < y i between its members are beal_asym_le v (x i) (y i),           *)
(*   beal_asym_eq v (x i) (y i), ~beal_asym_le v (y i) (x i).                *)
(* - pack is the function of the pair of indices and outer forgets the inner *)
(*   index: neither depends on u or v, which appear only in the relations    *)
(*   beal_asym_le (beal_asym_tensor u v), beal_asym_eq (beal_asym_tensor u   *)
(*   v). The type J of beal_asym_outer z comes from the context.             *)
(* - The congruence theorems for pack and outer are BEAL_ASYM_PACK_CONGR and *)
(*   BEAL_ASYM_OUTER_CONG.                                                   *)
(* - With representatives both sides of BEAL_ASYM_OUTER_CONST are the same   *)
(*   function of the pair of indices: it is proved by unfolding.             *)
(* - With max and abs taken at the indices (the form to use in other files)  *)
(*   pack and outer commute with them by definition.                         *)
(* - The hypotheses lib_ultrafilter u, lib_ultrafilter v are omitted where   *)
(*   the statement is proved here without them: BEAL_ASYM_EVENTUALLY_TENSOR, *)
(*   _ITER_MONO, _PACK_MONO, _PACK_CONGR, _MONOTONE_PACK hold for all nets;  *)
(*   _OUTER_LE needs v only (that v is not trivial).                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 37 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_lib_nets.ml";;
needs "Beal/beal_asymptotic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The tensor: the curried product of u and v *)
let beal_asym_tensor = new_definition
 `beal_asym_tensor (u:(I)net) (v:(J)net) = beal_nets_curry u v`;;

let beal_asym_pack = new_definition
 `beal_asym_pack (x:I->J->real) = \z:I#J. x (FST z) (SND z)`;;

let beal_asym_outer = new_definition
 `beal_asym_outer (z:I->real) = \p:I#J. z (FST p)`;;

(* the tensor of two ultrafilters is an ultrafilter *)
let BEAL_ASYM_TENSOR_ULTRAFILTER = prove
 (`!(u:(I)net) (v:(J)net).
        lib_ultrafilter u /\ lib_ultrafilter v
        ==> lib_ultrafilter (beal_asym_tensor u v)`,
  REWRITE_TAC[beal_asym_tensor; BEAL_NETS_CURRY_ULTRAFILTER]);;

let BEAL_ASYM_EVENTUALLY_TENSOR = prove
 (`!(u:(I)net) (v:(J)net) p.
        eventually p (beal_asym_tensor u v) <=>
        eventually (\i. eventually (\k. p (i,k)) v) u`,
  REWRITE_TAC[beal_asym_tensor; BEAL_NETS_EVENTUALLY_CURRY]);;

(* the projection to the outer index *)
let BEAL_ASYM_TENDSTO_FST_TENSOR = prove
 (`!(u:(I)net) (v:(J)net). lib_tendsto FST (beal_asym_tensor u v) u`,
  REWRITE_TAC[beal_asym_tensor; BEAL_NETS_TENDSTO_FST_CURRY]);;

let BEAL_ASYM_EVENTUALLY_FST_TENSOR = prove
 (`!(u:(I)net) (v:(J)net) p.
        ~trivial_limit v
        ==> (eventually (\z. p (FST z)) (beal_asym_tensor u v) <=>
             eventually p u)`,
  REWRITE_TAC[beal_asym_tensor; BEAL_NETS_EVENTUALLY_FST_CURRY]);;

let BEAL_ASYM_ITER_MONO = prove
 (`!(u:(I)net) (v:(J)net) f g.
        eventually (\i. beal_asym_le v (\k. f (i,k)) (\k. g (i,k))) u
        ==> beal_asym_le (beal_asym_tensor u v) f g`,
  ASM_SMT_TAC[beal_asym_le; BEAL_ASYM_EVENTUALLY_TENSOR; EVENTUALLY_MONO]);;

let BEAL_ASYM_PACK_MONO = prove
 (`!(u:(I)net) (v:(J)net) x y.
        eventually (\i. beal_asym_le v (x i) (y i)) u
        ==> beal_asym_le (beal_asym_tensor u v)
              (beal_asym_pack x) (beal_asym_pack y)`,
  ASM_SIMP_TAC[beal_asym_pack; BEAL_ASYM_ITER_MONO; ETA_AX]);;

(* The congruence of pack *)
let BEAL_ASYM_PACK_CONGR = prove
 (`!(u:(I)net) (v:(J)net) x y.
        eventually (\i. beal_asym_eq v (x i) (y i)) u
        ==> beal_asym_eq (beal_asym_tensor u v)
              (beal_asym_pack x) (beal_asym_pack y)`,
  ASM_SIMP_TAC[beal_asym_eq; EVENTUALLY_AND; BEAL_ASYM_PACK_MONO]);;

let BEAL_ASYM_MONOTONE_PACK = prove
 (`!(u:(I)net) (v:(J)net) x y.
        (!i. beal_asym_le v (x i) (y i))
        ==> beal_asym_le (beal_asym_tensor u v)
              (beal_asym_pack x) (beal_asym_pack y)`,
  ASM_SMT_TAC[BEAL_ASYM_PACK_MONO; ALWAYS_EVENTUALLY]);;

let BEAL_ASYM_OUTER_CONST = prove
 (`!(u:(I)net) (v:(J)net) a.
        beal_asym_eq (beal_asym_tensor u v)
          (beal_asym_outer (\i. a)) (\z. a)`,
  REWRITE_TAC[beal_asym_outer; BEAL_ASYM_EQ_REFL]);;

(* outer is monotone and respects equality for all nets: the congruence of   *)
(* outer                                                                     *)
let BEAL_ASYM_OUTER_MONO = prove
 (`!(u:(I)net) (v:(J)net) z t.
        beal_asym_le u z t
        ==> beal_asym_le (beal_asym_tensor u v)
              (beal_asym_outer z) (beal_asym_outer t)`,
  ASM_SMT_TAC[beal_asym_le; beal_asym_outer; BEAL_ASYM_EVENTUALLY_TENSOR;
    EVENTUALLY_MONO; ALWAYS_EVENTUALLY]);;

let BEAL_ASYM_OUTER_CONG = prove
 (`!(u:(I)net) (v:(J)net) z t.
        beal_asym_eq u z t
        ==> beal_asym_eq (beal_asym_tensor u v)
              (beal_asym_outer z) (beal_asym_outer t)`,
  ASM_SMT_TAC[beal_asym_eq; BEAL_ASYM_OUTER_MONO]);;

let BEAL_ASYM_OUTER_LE = prove
 (`!(u:(I)net) (v:(J)net) z t.
        lib_ultrafilter v
        ==> (beal_asym_le (beal_asym_tensor u v)
               (beal_asym_outer z) (beal_asym_outer t) <=>
             beal_asym_le u z t)`,
  ASM_SIMP_TAC[lib_ultrafilter; beal_asym_le; beal_asym_outer;
    BEAL_ASYM_EVENTUALLY_TENSOR; BEAL_NETS_EVENTUALLY_CONST]);;

type_invention_error := false;;
