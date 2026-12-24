/*
 * Requests in flight, and their cancellation (PLAN §11.2 *Editor integrity*, "cancellation"; the
 * performance gate "cancellation feedback within 200 ms").
 *
 * A request is superseded when the user acts again before its answer arrives: a new selection or
 * pick, another Insert, a move of the cursor, or an edit of the document.  The panel then says so
 * at once, in the same event handler (`diagram [limit/cancelled]: …`), and drops the answer when it
 * arrives: a late answer is never shown and a late edit is never applied.  Lean's RPC has no
 * client-side cancellation, so the server still computes the answer; its edits are versioned, and
 * the server itself drops an answer computed while the document changed (`limit/cancelled`).
 */
import * as React from 'react'
import { useClientNotificationEffect } from '@leanprover/infoview'

/** One request in flight. `kind` groups requests that the same events cancel. */
export interface Ticket {
  id: number; kind: string; what: string; cancelled?: string
  /** where the editor's cursor was when the request was made */
  at?: { uri: string; line: number; character: number }
}

export class Inflight {
  private seq = 0
  private live = new Map<number, Ticket>()
  /** Answers that arrived after their request was cancelled (and were dropped). */
  discarded = 0
  onDiscard?: () => void

  begin(kind: string, what: string, at?: Ticket['at']): Ticket {
    const t: Ticket = { id: ++this.seq, kind, what, at }
    this.live.set(t.id, t)
    return t
  }
  /** The answer of `t` arrived: may it be used?  `false` (it was cancelled): drop it. */
  settle(t: Ticket): boolean {
    if (!t.cancelled && this.live.delete(t.id)) return true
    this.discarded++
    console.debug(`diagram: dropped the late answer to ${t.what} (${t.cancelled ?? 'superseded'})`)
    this.onDiscard?.()
    return false
  }
  /** Cancel the requests in flight that satisfy `pred`; returns them. */
  cancel(reason: string, pred: (t: Ticket) => boolean = () => true): Ticket[] {
    const ts = [...this.live.values()].filter(pred)
    for (const t of ts) { t.cancelled = reason; this.live.delete(t.id) }
    return ts
  }
  get size(): number { return this.live.size }
}

/** The coded feedback for cancelled requests (`docs/Conventions.md` §9, `limit/cancelled`). */
export function cancelMessage(ts: Ticket[], reason: string): string {
  const what = ts.map(t => t.what).join(' and ')
  return `diagram [limit/cancelled]: ${what} was cancelled (${reason}); its answer is ignored and nothing was edited`
}

/**
 * The requests of one panel of document `uri`.  `cancel(reason, pred)` cancels and shows
 * `cancelMessage` through `show`; an edit of the document cancels every request, and closing the
 * panel cancels them silently.  `counts` (cancellations shown, answers dropped) is exposed on the
 * panel as `data-cancelled` and `data-discarded`, for the browser harness.
 */
export function useInflight(uri: string | undefined, show: (msg: string, ts: Ticket[]) => void) {
  const ref = React.useRef<Inflight>()
  if (!ref.current) ref.current = new Inflight()
  const inf = ref.current
  const [counts, setCounts] = React.useState({ cancelled: 0, discarded: 0 })
  inf.onDiscard = () => setCounts(c => ({ ...c, discarded: inf.discarded }))
  const showRef = React.useRef(show)
  showRef.current = show
  const cancel = React.useCallback((reason: string, pred?: (t: Ticket) => boolean): boolean => {
    const ts = inf.cancel(reason, pred)
    if (ts.length === 0) return false
    showRef.current(cancelMessage(ts, reason), ts)
    setCounts(c => ({ ...c, cancelled: c.cancelled + 1 }))
    return true
  }, [inf])
  useClientNotificationEffect('textDocument/didChange', (p: any) => {
    if (uri === undefined || p?.textDocument?.uri === uri) cancel('the document was edited')
  }, [uri, cancel])
  React.useEffect(() => () => { inf.cancel('the panel was closed') }, [inf])
  return { inf, cancel, counts }
}
