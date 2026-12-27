(* ========================================================================= *)
(* The energy inequality between three radial profiles on three slope        *)
(* sectors (beal_prof_energy_le si sj sk f g h), and its stability           *)
(* (monotonicity, constants, sums, dilation).                                *)
(*                                                                           *)
(* Encoding. Sectors are si, sj, sk; x in a sector is                        *)
(* x IN beal_cone_sector_set si.                                             *)
(* Inputs: Beal/beal_cone_sector.ml: the type beal_sector,                   *)
(* beal_cone_sector_set.                                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_sector.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* If two momenta in the sectors si and sj sum to one in sk, the output      *)
(* energy is at most the sum of the input energies                           *)
let beal_prof_energy_le = new_definition
 `beal_prof_energy_le (si:beal_sector) (sj:beal_sector) (sk:beal_sector)
                      (f:real->real) (g:real->real) (h:real->real) <=>
    !x y z r1 r2 r.
        x IN beal_cone_sector_set si /\ y IN beal_cone_sector_set sj /\
        z IN beal_cone_sector_set sk /\
        &0 <= r1 /\ &0 <= r2 /\ &0 < r /\
        r1 + r2 = r /\ r1 * x + r2 * y = r * z
        ==> r * h r <= r1 * f r1 + r2 * g r2`;;

let BEAL_PROF_WEIGHT_MONO = prove
 (`!(f:real->real) g r.
        &0 <= r /\ (!r. &0 < r ==> f r <= g r) ==> r * f r <= r * g r`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `r = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_LE_REFL];
    ASM_SMT_TAC[REAL_LE_LMUL]]);;

let BEAL_PROF_ENERGY_LE_MONO = prove
 (`!si sj sk f g h f' g' h'.
        beal_prof_energy_le si sj sk f g h /\
        (!r. &0 < r ==> f r <= f' r) /\
        (!r. &0 < r ==> g r <= g' r) /\
        (!r. &0 < r ==> h' r <= h r)
        ==> beal_prof_energy_le si sj sk f' g' h'`,
  REWRITE_TAC[beal_prof_energy_le] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`x:real`; `y:real`; `z:real`; `r1:real`; `r2:real`; `r:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`h':real->real`; `h:real->real`; `r:real`]
    BEAL_PROF_WEIGHT_MONO) THEN
  MP_TAC(SPECL [`f:real->real`; `f':real->real`; `r1:real`]
    BEAL_PROF_WEIGHT_MONO) THEN
  MP_TAC(SPECL [`g:real->real`; `g':real->real`; `r2:real`]
    BEAL_PROF_WEIGHT_MONO) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC);;

let BEAL_PROF_ENERGY_LE_CONST = prove
 (`!si sj sk t. beal_prof_energy_le si sj sk (\r. t) (\r. t) (\r. t)`,
  ASM_SMT_TAC[beal_prof_energy_le]);;

let BEAL_PROF_ENERGY_LE_ADD = prove
 (`!si sj sk f g h f' g' h'.
        beal_prof_energy_le si sj sk f g h /\
        beal_prof_energy_le si sj sk f' g' h'
        ==> beal_prof_energy_le si sj sk
              (\r. f r + f' r) (\r. g r + g' r) (\r. h r + h' r)`,
  ASM_SMT_TAC[beal_prof_energy_le]);;

let BEAL_PROF_ENERGY_LE_DILATE = prove
 (`!si sj sk f g h t.
        beal_prof_energy_le si sj sk f g h /\ &0 < t
        ==> beal_prof_energy_le si sj sk
              (\r. f (t * r)) (\r. g (t * r)) (\r. h (t * r))`,
  REWRITE_TAC[beal_prof_energy_le] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`x:real`; `y:real`; `z:real`; `t * r1:real`; `t * r2:real`;
    `t * r:real`]) THEN
  ASM_SMT_TAC[REAL_LE_MUL; REAL_LT_MUL; REAL_MUL_ASSOC;
    REAL_ADD_LDISTRIB; REAL_LE_LMUL_EQ]);;

type_invention_error := false;;
