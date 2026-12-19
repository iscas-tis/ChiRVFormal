package rvspeccore.checker

import chisel3._

/** Counter/timer/performance observations depend on the implementation clock
  * and event sources. Excluding an access means excluding that instruction's
  * comparison, not asserting its counter value or changing the frontend domain.
  */
object ImplementationCSRScope {
  def address(addr: UInt): Bool = {
    require(addr.getWidth == 12)
    val counters = (addr >= "hc00".U && addr <= "hc1f".U) ||
      (addr >= "hc80".U && addr <= "hc9f".U) ||
      (addr >= "hb00".U && addr <= "hb1f".U) ||
      (addr >= "hb80".U && addr <= "hb9f".U)
    val events = (addr >= "h323".U && addr <= "h33f".U) ||
      (addr >= "h723".U && addr <= "h73f".U)
    val controls = Seq(0x120, 0x14d, 0x15d, 0x320, 0x321, 0x322, 0x721, 0x722, 0xda0)
      .map(value => addr === value.U(12.W))
      .reduce(_ || _)
    counters || events || controls
  }

  def instruction(inst: UInt): Bool = {
    require(inst.getWidth == 32)
    val function = inst(14, 12)
    val csr = inst(6, 0) === "h73".U &&
      (function === 1.U || function === 2.U || function === 3.U ||
        function === 5.U || function === 6.U || function === 7.U)
    csr && address(inst(31, 20))
  }
}
