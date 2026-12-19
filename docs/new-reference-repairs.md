# Reference repairs after the 91-assertion proof snapshot

The baseline is `f885c55ad3964bbbead0f3edf3469cbb48ec85ee`. These changes
repair reference semantics and checker wiring identified during the NutCore
IMC/exception proof. They do not modify the NutCore DUT, introduce assumptions,
or regenerate its FIRRTL/Coq snapshot. The existing 7 unconditional and 84
conditional proofs remain statements about that frozen baseline, not certificates
for the repaired reference source.

## Repairs

| Finding | Production change |
| --- | --- |
| Superpage address composition used PPN masks on byte addresses | Merge the full 44-bit PPN with the appropriate virtual page-number fields, then append the unchanged 12-bit page offset. The same helper serves data and instruction walks. The existing misaligned-superpage rejection remains. |
| Physical address bits above bit43 were cleared | Complement the mask in the PPN domain before address concatenation, preserving the full 56-bit Sv39 physical address. No DUT-specific 32-bit truncation. |
| Noncanonical Sv39 virtual addresses were accepted | Require virtual bits63:39 to equal copies of bit38 before either walk starts. |
| Fetch permission check was effectively constant true | Apply the actual selected leaf's X/U flags and privilege checks. SUM never permits supervisor execution of a user page; MXR affects data reads, not execution permission. |
| Unsupported SATP modes modified the CSR | Validate the entire post-RW/RS/RC candidate. Accept Bare and, with the RV64 TLB function enabled, Sv39; otherwise keep the entire old SATP word. The model has no Sv32/Sv48/Sv57 walker. |
| SEPC bit0 was writable/readable | Mask bit0 and apply a clearing write side effect. With IALIGN32, mask bit1 on reads and exception returns. Trap EPC saves clear bit0. |
| Reserved or absent MPP values were retained | Normalize unsupported MPP encodings to implemented M mode. Preserve supported U/S/M encodings. |
| MRET below M retained MPRV | Clear MPRV when the destination privilege is below M; preserve it when returning to M. |
| Instruction access-fault trap values contained instruction bits | Use the faulting instruction's current virtual PC instead of instruction encoding. The present interface does not separately report a later halfword fetch fault address. |
| Delegated breakpoint STVAL contained the EBREAK encoding | Select the architecturally permitted uninformative zero value, consistently with machine breakpoint handling. |
| ITLB PTE data ports3–5 remained invalid | Connect separate level-filtered instruction queues in both CheckerWithState and CheckerWithAction, using the existing ITLB report input. CheckerWithResult remains a wrapper. |

SATP filtering is selected statically for its CSR entry, rather than replicated
across every CSR. Other repairs above remain in place.

## NutCore counter/time/performance verification boundary

NutCore enables the optional `IgnoreImplementationCSRs` formal setting. Other
users retain the original default of checking every selected instruction.
This setting excludes only the six Zicsr access forms to these address groups:

| Addresses | Excluded implementation-dependent group |
| --- | --- |
| 0xC00–0xC1F, 0xC80–0xC9F | cycle/time/instret and user performance counters, including high halves |
| 0xB00–0xB1F, 0xB80–0xB9F | machine counters and high halves, including platform counter slots |
| 0x323–0x33F, 0x723–0x73F | machine performance-event selectors and high halves |
| 0x120, 0x320 | supervisor/machine counter inhibition |
| 0x321, 0x322, 0x721, 0x722 | cycle/retirement counter configuration and high halves |
| 0x14D, 0x15D | supervisor timer comparison and high half |
| 0xDA0 | supervisor performance-counter overflow status |

The original 34-entry CSR comparison table already omits these counters.
That alone is insufficient: their reads can affect GPRs and later instructions.
CheckerWithState therefore uses its existing excluded-instruction sync path:
it skips the counter instruction's comparisons and imports the supplied DUT
post-state and next PC. CheckerWithResult keeps its existing wrapper wiring;
CheckerWithAction skips that instruction's comparisons without stored state.
Excluded-instruction event reports are also outside this comparison boundary.
**No correctness claim is made for that instruction's GPR, PC, CSR or trap
effects, or for the imported state itself.** Checks resume for subsequent
ordinary instructions relative to that boundary state.

No frontend assumption, instruction-domain restriction, arbitrary counter-value
equality or new DUT assume is added. Identification CSRs, PMP, mstatus/sstatus,
SATP, trap CSRs, mcounteren and scounteren remain checked. The latter two
registers' values remain in scope; permission effects on excluded counter
instructions are not certified. ECALL/MRET/SRET and non-CSR instructions cannot
be excluded merely because instruction bits resemble a counter address.

The automatic mcycle/minstret update introduced in `d0a14a41` is withdrawn.
Their timing/increment behavior is intentionally outside this project's
correctness scope, not repaired to force agreement with a particular DUT.

## Validation and delivered files

The preceding repair commit `d0a14a41` passed 20 local regressions, including
eight existing DIV/C-extension cases. That is a historical result, including
the now-withdrawn counter experiment, not a proof of the current scope policy.
The two newly added regression source files are removed from the delivered tree
at the user's request; local validation fixtures and logs remain outside Git.
The scope policy is validated separately for address boundaries, all six CSR
forms, the optional flag, and resumption of GPR/CSR checks after synchronization
through both CheckerWithState and CheckerWithResult. The follow-up run passed
8 tests in 3 suites, including 5 scope-policy tests; no test source is delivered.

## Remaining interface and verification limits

* Asynchronous interrupts and an external instruction-access-fault input are
  not implemented by the synchronous exception interface. This patch does not
  pretend that zero interrupt number models actual interrupts.
* Feeding ITLB queues does not solve missing cached-PTE reports on DUT TLB hits,
  cross-layer bypass on an empty queue, or reference traversal/report ownership.
  These require an explicit checker protocol; no new DUT assumptions are added.
* Counter/time/performance instructions are deliberately outside the comparison
  scope described above; no counter timing correctness is claimed.
* Atomic page-table A/D updates, PMP, complete WARL behavior and every optional
  CSR are not certified by these regressions.
* A refreshed assertion result requires regenerating the model and migrating
  the proofs; the old generated model is intentionally unchanged.

## Specification references

* [Supervisor: Sv39 translation, SATP and SEPC](https://docs.riscv.org/reference/isa/priv/supervisor.html)
* [Machine: MPP, MPRV, counters and trap values](https://docs.riscv.org/reference/isa/priv/machine.html)
