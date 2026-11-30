theory Antihydra_Arithmetic_Release
  imports Antihydra_Family_Iteration Antihydra_Macro_Grammar
begin

text \<open>The arithmetic source contract records the total source-eight
orbit and its centered coordinate. The ledger is initialized to zero.
Physical returns and a possible machine halt are separate obligations.\<close>

theorem antihydra_arithmetic_release_contract:
  "antihydra_family_orbit 8 0 = 8 \<and>
   antihydra_family_orbit 8 1 = 12 \<and>
   antihydra_family_orbit 8 2 = 18 \<and>
   antihydra_family_orbit 8 3 = 27 \<and>
   antihydra_family_balance 8 0 0 = 0 \<and>
   (\<forall>H. antihydra_family_step H = H + H div 2) \<and>
   (\<forall>H. antihydra_family_step H = (3*H) div 2) \<and>
   (\<forall>n. antihydra_family_orbit 8 (Suc n) - 8 =
      (3*(antihydra_family_orbit 8 n - 8)) div 2 + 4) \<and>
   (\<forall>D n. antihydra_family_orbit (D+1) n = mahler_orbit D n + 1)"
proof (intro conjI allI)
  show "antihydra_family_orbit 8 0 = 8" by simp
  from antihydra_startup_total_coordinates(1)
  show "antihydra_family_orbit 8 1 = 12" "antihydra_family_orbit 8 2 = 18"
    "antihydra_family_orbit 8 3 = 27" by simp_all
  show "antihydra_family_balance 8 0 0 = 0"
    by (simp add: antihydra_family_balance_def)
  show "antihydra_family_step H = H + H div 2" for H
    by (rule antihydra_family_step_def)
  show "antihydra_family_step H = (3*H) div 2" for H
    by (rule antihydra_family_step_floor)
  show "antihydra_family_orbit 8 (Suc n) - 8 =
    (3*(antihydra_family_orbit 8 n - 8)) div 2 + 4" for n
    by (rule antihydra_startup_total_coordinates(3))
  show "antihydra_family_orbit (D+1) n = mahler_orbit D n + 1" for D n
    by (rule antihydra_family_centered_orbit)
qed

corollary antihydra_arithmetic_matches_literal_startup:
  "ah_section (-4) (nat (antihydra_family_balance 8 0 0))
    (antihydra_family_orbit 8 0 - 4) ((ah_step ^^ 11) ah_blank)"
  using startup_section_invariant
  by (simp add: antihydra_family_balance_def blank_startup_is_eleven_steps)

ML \<open>
  val checked = @{thms antihydra_arithmetic_release_contract
    antihydra_arithmetic_matches_literal_startup};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Antihydra arithmetic release depends on an untrusted proof";
  val contract = @{thm antihydra_arithmetic_release_contract};
  val expected = @{prop "antihydra_family_orbit 8 0 = 8 \<and>
   antihydra_family_orbit 8 1 = 12 \<and>
   antihydra_family_orbit 8 2 = 18 \<and>
   antihydra_family_orbit 8 3 = 27 \<and>
   antihydra_family_balance 8 0 0 = 0 \<and>
   (\<forall>H. antihydra_family_step H = H + H div 2) \<and>
   (\<forall>H. antihydra_family_step H = (3*H) div 2) \<and>
   (\<forall>n. antihydra_family_orbit 8 (Suc n) - 8 =
      (3*(antihydra_family_orbit 8 n - 8)) div 2 + 4) \<and>
   (\<forall>D n. antihydra_family_orbit (D+1) n = mahler_orbit D n + 1)"};
  val _ = if Thm.prop_of contract aconv expected
    andalso null (Thm.hyps_of contract) andalso Thm.nprems_of contract = 0
    andalso null (Thm.tpairs_of contract) then ()
    else error "Antihydra arithmetic release contract is not kernel checked";
  val payload = "{\"version\":1,\"family\":\"antihydra\",\"source\":8,\"ledger\":0,\"step\":\"H+H//2\",\"excess_offset\":8,\"centered_offset\":1,\"index\":\"arithmetic\"}\n";
  val _ = Export.export @{theory}
    (Path.explode_binding0 "antihydra-arithmetic-v1.json") [XML.Text payload];
\<close>

end
