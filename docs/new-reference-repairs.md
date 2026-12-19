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
| Counters did not automatically advance | Count every RiscvCore clock in mcycle, and only valid nonexceptional instructions in minstret. Honor mcountinhibit.CY/IR, explicit CSR-write priority, 64-bit wrapping, and RV32 low/high carry. |
| Instruction access-fault trap values contained instruction bits | Use the faulting instruction's current virtual PC instead of instruction encoding. The present interface does not separately report a later halfword fetch fault address. |
| Delegated breakpoint STVAL contained the EBREAK encoding | Select the architecturally permitted uninformative zero value, consistently with machine breakpoint handling. |
| ITLB PTE data ports3–5 remained invalid | Connect separate level-filtered instruction queues in both CheckerWithState and CheckerWithAction, using the existing ITLB report input. CheckerWithResult remains a wrapper. |

SATP filtering is selected statically for its CSR entry, rather than replicated
across every CSR. RiscvTrans preserves pure instruction effects; RiscvCore adds
clock/retirement counting using the existing commit signals, without new ports.

## Regression coverage

`ReferenceRepairRegressionSpec` exercises actual `PageTableWalk`,
`PageTableWalkIFetch`, and `RiscvTrans` implementations:

* 4KiB, 2MiB and 1GiB leaves, positive/negative canonical virtual addresses,
  high physical PPN bits, and the former `PPN=0, VA=0x1000` 2MiB failure;
* misaligned 2MiB/1GiB leaves and noncanonical addresses;
* instruction X permission, U/S isolation, SUM and MXR distinctions;
* unsupported SATP writes, including a mode changed by CSRRS, and all six CSR
  operation forms on supported modes;
* SEPC reads/writes and return alignment, reserved MPP, MRET MPRV, and
  delegated EBREAK STVAL;
* RV32/RV64 idle cycles, successful retirement versus exceptions, counter
  inhibition, explicit writes, old-value reads and low-word carry.

`CheckerRepairRegressionSpec` drives real instruction PTE reports through both
checker implementations with DTLB reports inactive. It checks successful fetch,
nonexecutable-leaf page fault, and recovery using their production assertions.

Validation command (Chisel3.6.0, Scala2.12.17):

```sh
sbt -batch -J-Xmx8G -J-XX:ActiveProcessorCount=8 \
  'testOnly rvspeccore.core.ReferenceRepairRegressionSpec rvspeccore.checker.CheckerRepairRegressionSpec rvspeccore.core.CSRAccessRegressionSpec rvspeccore.core.RVConfigSpec rvspeccore.core.Stage12RegressionSpec'
```

Validation result: **20 tests passed, 0 failed, 5 suites**, including the eight
existing DIV/C-extension regressions. The test run took 3m25s; sbt's test task
including compilation took 230s. Only the files changed by this repair were
formatted. The workspace's pre-existing CSR test edits and staged deletion of
the historical regression file were preserved; the latter was read from Git
into an external test source for validation, without restoring it in the worktree.

## Remaining interface and verification limits

* Asynchronous interrupts and an external instruction-access-fault input are
  not implemented by the synchronous exception interface. This patch does not
  pretend that zero interrupt number models actual interrupts.
* Feeding ITLB queues does not solve missing cached-PTE reports on DUT TLB hits,
  cross-layer bypass on an empty queue, or reference traversal/report ownership.
  These require an explicit checker protocol; no new DUT assumptions are added.
* Counter values are measured on reference clock boundaries. Their equality to
  earlier DUT execution-stage samples still needs a proved timing relation;
  automatic counting alone cannot establish it.
* Atomic page-table A/D updates, PMP, complete WARL behavior and every optional
  CSR are not certified by these regressions.
* A refreshed 91-assertion result requires regenerating the model and migrating
  the proofs; the old generated model is intentionally unchanged.

## Specification references

* [Supervisor: Sv39 translation, SATP and SEPC](https://docs.riscv.org/reference/isa/priv/supervisor.html)
* [Machine: MPP, MPRV, counters and trap values](https://docs.riscv.org/reference/isa/priv/machine.html)
