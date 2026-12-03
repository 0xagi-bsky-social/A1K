from domains_pair import H
import fast17
fast17.H=H
fast17.tight.H=H
if __name__=='__main__':
    def difficulty(item):
        label=item.split()[0]
        summary=(H/label/'results.log').read_text().splitlines()[-1].split()
        return int(summary[3]),int(summary[-1])
    fast17.run(sorted((H/'tasks.txt').read_text().splitlines(),key=difficulty))
