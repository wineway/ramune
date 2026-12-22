(* Supplemental differential tests only. No proof uses the extracted code. *)
From Coq Require Import Extraction ExtrOcamlBasic ExtrOcamlNatBigInt ExtrOcamlZBigInt.
Require Import Step Window Library.
Extraction Language OCaml.
Set Extraction KeepSingleton.
Extract Constant Nat.leb => "Z.leq".
Extract Constant Nat.ltb => "Z.lt".
Extract Constant Nat.modulo => "(fun a b -> if Z.equal b Z.zero then a else Z.rem a b)".
Extract Constant Nat.div => "(fun a b -> if Z.equal b Z.zero then Z.zero else Z.div a b)".
Extract Constant Nat.pow => "(fun a b -> Z.pow a (Z.to_int b))".
Definition drive c e := step reference c e empty_effects.
Extraction "model.ml" src_core_core drive src_core_view src_core_term_at src_core_config_at
  src_core_inspect src_core_base src_core_limits src_core_last_position src_core_pre_electing
  src_core_read_round src_core_pending_change src_core_pending_application src_application_last
  src_core_can_campaign src_core_writing src_core_idle src_core_match_index.
